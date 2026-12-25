-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Courier
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Panel

/-!
# Slot rotation

Every site of a market belongs to a row. Run a market per anchor;
place each row in its slot obtained by rotation according to a
permutation. Views of supply stacks are reindexed by this placement;
key data are replicated at all rows.

Here we implement ties. Moves stay local. Links run between
slots related by a common permutation (one of two), so we can
ship them, paying for live bits precisely, up to process overhead.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp
open scoped Classical

-- Large nested data types
set_option synthInstance.maxSize 2048

open Mail

namespace Data

variable {c : Scale} (g : Data c) (f : Focus c) (σ : Perm f)

def place (j : g.Row) : Perm f := σ ^ j.val

/-- Switch to slot coordinates. -/
def paint : Equiv.Perm (g.Rolls f) where
  toFun Y s a t := Y ((g.place f σ (g.ends a t).1).symm s) a t
  invFun y i a t := y (g.place f σ (g.ends a t).1 i) a t
  left_inv _ := by simp
  right_inv _ := by simp

lemma paint_at (Y : g.Rolls f) (i : Slot f) (a : g.Edge) (t) (j : g.Row)
    (e : (g.ends a t).1 = j) :
    (g.paint f σ Y) (g.place f σ j i) a t = Y i a t := by
  simp [paint, e]

abbrev Charts (b : ℕ) := g.Row → g.Keys f b

variable {b : ℕ}

def chart (K : g.Keys f b) : g.Charts f b :=
  fun j s => K ((g.place f σ j).symm s)

lemma chart_place (K : g.Keys f b) (j : g.Row) (i) :
    g.chart f σ K j (g.place f σ j i) = K i := by simp [chart]

def movesOK (C : g.Charts f b) (y : g.Rolls f) :=
  ∀ (a : g.Move) (s : Slot f), Tied (C a.1 s) (y s) (g.move a)

set_option maxHeartbeats 4000000 in
lemma moves_gates :
    Gates (fun p : g.Charts f b × _ => g.movesOK f p.1 p.2)
      (f.hop * c.S ^ ⌜10000⌝) := by
  unfold movesOK; (suffices q0 : (tally fun (i : Base.Move g.toBase) => (tally fun (i_1 : Slot f) => (tally fun (i_2 : Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
                     (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : Charts g f b × Rolls g f) => i_2.val) (span fun (s : Charts g f b × Rolls g f) => ((s.1 i.1 i_1).width (Base.move g.toBase i)).val) + (OfNat.ofNat
                     (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin (spool f))) + Nat.card (Slot f)) + Nat.card (Base.Move g.toBase) ≤ Focus.hop f * c.S ^ shield
                     (OfNat.ofNat (nat_lit 10000)) from (by
                      set_option backward.isDefEq.respectTransparency false in
                      let q2 := g.toBase
                      have q4 := @Finite.of_fintype (Fin (spool f)) (Fin.fintype (spool f))
                      have q6 := @Finite.of_fintype (Base.Row q2) (Fin.fintype (q2.F.m + 1))
                      have q9 := @Finite.of_fintype (Base.Rung q2) (Fin.fintype q2.F.m)
                      have q10 := @Finite.instProd _ _ q9 (@Euc.Frame.finite c.k q2.F)
                      have q11 := @Finite.instProd _ _ (@Euc.Frame.finite c.k q2.F) (@Euc.Frame.finite c.k q2.F)
                      have q12 := @Finite.instSum _ _ (@Finite.instProd _ _ q6 q11) (@Finite.instProd _ _ Bool.instFinite q10)
                      have q13 := @Finite.instProd _ _ Bool.instFinite (@Finite.of_fintype (Fin c.k) (Fin.fintype c.k))
                      have q14 := @Key.bus_finite _ (@Finite.instSum _ _ q12 q13) (spool f) b
                      have q15 := @Pi.finite _ _ (@Finite.of_fintype (Slot f) (Fin.fintype f.b)) (fun (q8 : Slot f) => q14)
                      have q16 := @Pi.finite _ _ q6 (fun (q7 : Base.Row q2) => q15)
                      have q21 := @Pi.finite _ _ q4 (fun (q20 : Fin (spool f)) => Bool.instFinite)
                      have q22 := @Pi.finite _ _ Bool.instFinite (fun (q19 : Bool) => q21)
                      have q23 := @Pi.finite _ _ (@Finite.instSum _ _ q12 q13) (fun (q18 : Base.Edge q2) => q22)
                      have q24 := @Pi.finite _ _ (@Finite.of_fintype (Slot f) (Fin.fintype f.b)) (fun (q17 : Slot f) => q23)
                      have q26 := @Cost.fst _ _ _ _ _ _ _ (fun s => s) (@Cost.own (Charts g f b × Rolls g f) instBusProd)
                      have q30 := @Cost.snd _ _ _ _ _ _ _ (fun s => s) (@Cost.own (Charts g f b × Rolls g f) instBusProd)
                      have q38 := @Gates.allFin _ (@Finite.of_fintype (Slot f) (Fin.fintype f.b))
                      have q39 := fun (q1 : Base.Move q2) => have q36 := (fun (q3 : Slot f) => have q27 := (Cost.map (Cost.eval (Cost.eval q26 q1.1) q3) (Key.bus_proj_width (Base.Edge q2) (spool f) b) :); have q28 := (Cost.map
                        (Cost.eval q27 (Base.move q2 q1)) (@Gates.fin_val (spool f + 1)) :); have q31 := (Cost.eval (Cost.eval (Cost.eval q30 q3) (Base.move q2 q1)) false :); have q32 := (Cost.eval (Cost.eval (Cost.eval q30 q3)
                        (Base.move q2 q1)) true :); have q34 := (fun (q5 : Fin (spool f)) => have q25 := (@Cost.const (Charts g f b × Rolls g f) ℕ instBusNat (Deck.own (Charts g f b × Rolls g f)) q5.val :);
                        have q29 := (@Cost.ltNat _ _ _ _ _ _ (@Finite.instProd _ _ q16 q24) q25 q28 :); have q33 := (Cost.map (Cost.pair (Cost.eval q31 q5) (Cost.eval q32 q5)) (@Gates.eq_pin _ _ instFinitePinBool) :); (Cost.map
                        (Cost.pair q29 q33) Gates.impProp :) :); (Cost.map (@Cost.lam _ _ _ q4 _ _ _ _ q34) (@Gates.allFin _ q4) :) :); have q37 := (@Cost.lam (Charts g f b × Rolls g f) (Slot f) (Deck.own (Charts g f b × Rolls g f))
                        (@Finite.of_fintype (Slot f) (Fin.fintype f.b)) (fun i => Prop) _ (fun s i => Tied (s.1 q1.1 i) (s.2 i) (Base.move q2 q1)) (fun (i : Slot f) => (tally fun (i_1 : Fin (spool f)) => OfNat.ofNat
                        (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : Charts g f b × Rolls g f) => i_1.val) (span fun
                        (s : Charts g f b × Rolls g f) => ((s.1 q1.1 i).width (Base.move q2 q1)).val) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool) + OfNat.ofNat (nat_lit 1)) + Nat.card (Fin
                        (spool f))) q36 :); (Cost.map q37 q38 :)
                      have q40 := @Cost.lam _ _ _ (@Finite.instProd _ _ (@Finite.of_fintype _ _) (@Finite.instProd _ _ (@Euc.Frame.finite _ _) (@Euc.Frame.finite _ _))) _ _ _ _ q39
                      have q41 := Cost.map q40 (@Gates.allFin _ (@Finite.instProd _ _ q6 q11))
                      exact Cost.le q41 q0)); (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := c.S ^ shield 10000
                                               let q3 := Focus.hop f * q2
                                               let q4 := g.F
                                               let q5 := q4.m + 1
                                               have q6 := @Finite.instProd _ _ (@Euc.Frame.finite c.k q4) (@Euc.Frame.finite c.k q4)
                                               have q7 := @Finite.instProd _ _ (@Finite.of_fintype (Fin q5) (Fin.fintype q5)) q6
                                               have q8 := @Finite.of_fintype (Fin f.b) (Fin.fintype f.b)
                                               have q9 := @Finite.of_fintype (Fin (spool f)) (Fin.fintype (spool f))
                                               let q10 := spool f + 1
                                               let q11 := Nat.card (Fin (spool f))
                                               let q12 := tally fun (i : Fin q5 × q4.Site × q4.Site) =>
                                                 (tally fun (i_1 : Fin f.b) => (tally fun (i_2 : Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat
                                                                                  (nat_lit 16) * max (span fun (s : (Fin q5 → Fin f.b → Key ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k)
                                                                                  (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool)) => i_2.val) (span fun
                                                                                  (s : (Fin q5 → Fin f.b → Key ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k)
                                                                                  (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool)) => ((s.1 i.1 i_1).width
                                                                                  (Base.move g.toBase i)).val) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool) + OfNat.ofNat
                                                                                  (nat_lit 1)) + q11) + Nat.card (Fin f.b)
                                               let q13 := Nat.card (Fin q5 × q4.Site × q4.Site)
                                               let q14 := q12 + q13
                                               let q16 := Oom.V c.M
                                               let q17 := Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) q16 Oom.dotZ)
                                               let q19 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                 (Int.negSucc 500000000000000000000000000000000000000000000000000000000000000000000052500000000000004999999999999999999999999999999999999998499999999999999999) q16 Oom.dotZ)
                                               let q20 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q16 Oom.dotZ)
                                               let q21 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 105000000000000009999999999999999999999999999999999999996999999999999999999) q16 Oom.dotZ)
                                               let q22 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 833333333333333333333333333333333333249749999999999999999) q16 Oom.dotZ)
                                               let q23 := Oom.dot (Int.negSucc 9998999999999999999999999999999999998996999999999999999999) q16 Oom.dotZ
                                               let q24 := Oom.dot (Int.ofNat 21) Oom.dotU q23
                                               let q25 := Oom.dot (Int.ofNat 23) Oom.dotU (Oom.dot (Int.negSucc 9999999999999999999999999999999999998995999999999999999999) q16 Oom.dotZ)
                                               have q28 := Oom.fuse_nil (Int.ofNat 1)
                                                 (Int.ofNat 500000000000000000000000000000000000000000000000000000000000000000000052500000000000004999999999999999999999999999999999999998500000000000000000)
                                                 (Int.ofNat 500000000000000000000000000000000000000000000000000000000000000000000052500000000000004999999999999999999999999999999999999998499999999999999999999999999999999999)
                                               have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q16
                                                 (Int.negSucc 500000000000000000000000000000000000000000000000000000000000000000000052500000000000004999999999999999999999999999999999999998499999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                                                 (Int.ofNat 0))
                                               have q30 := @Eq.refl ℤ (Int.negSucc 500000000000000000000000000000000000000000000000000000000000000000000052500000000000004999999999999999999999999999999999999998499999999999999999999999999999999998)
                                               have q31 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q30
                                               have q33 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
                                               have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q37 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000009999999999999999999999999999999999999997000000000000000000)
                                                 (Int.ofNat 105000000000000009999999999999999999999999999999999999996999999999999999999999999999999999997)
                                               have q38 := Oom.fuse_cancel _ _ _ _ _ _ q37 q16 (Int.negSucc 105000000000000009999999999999999999999999999999999999996999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q39 := @Eq.refl ℤ (Int.negSucc 105000000000000009999999999999999999999999999999999999996999999999999999999999999999999999996)
                                               have q40 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 3) (Int.negSucc 999999999999999999) (Int.negSucc 0) q39
                                               have q42 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 833333333333333333333333333333333333249750000000000000000)
                                                 (Int.ofNat 833333333333333333333333333333333333249749999999999999999999999999999999999)
                                               have q43 := Oom.fuse_cancel _ _ _ _ _ _ q42 q16 (Int.negSucc 833333333333333333333333333333333333249749999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q44 := @Eq.refl ℤ (Int.negSucc 833333333333333333333333333333333333249749999999999999999999999999999999998)
                                               have q45 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q44
                                               have q47 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9998999999999999999999999999999999998997000000000000000000)
                                                 (Int.ofNat 9998999999999999999999999999999999998996999999999999999999999999999999999979)
                                               have q48 := Oom.fuse_cancel _ _ _ _ _ _ q47 q16 (Int.negSucc 9998999999999999999999999999999999998996999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q49 := @Eq.refl ℤ (Int.negSucc 9998999999999999999999999999999999998996999999999999999999999999999999999978)
                                               have q50 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 21) (Int.negSucc 999999999999999999) (Int.negSucc 0) q49
                                               have q52 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999998996000000000000000000)
                                                 (Int.ofNat 9999999999999999999999999999999999998995999999999999999999999999999999999977)
                                               have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 q16 (Int.negSucc 9999999999999999999999999999999999998995999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q54 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999998995999999999999999999999999999999999976)
                                               have q55 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 23) (Int.negSucc 999999999999999999) (Int.negSucc 0) q54
                                               have q57 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1428428571428571428571428571428571428428142857142857142857)
                                                 (Int.ofNat 1428428571428571428571428571428571428428142857142857142856999999999999999996)
                                               have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 q16 (Int.negSucc 1428428571428571428571428571428571428428142857142857142856) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q59 := @Eq.refl ℤ (Int.negSucc 1428428571428571428571428571428571428428142857142857142856999999999999999995)
                                               have q60 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 0) q59
                                               have q64 := fun (q15 : Oom.Miss false q17 → False) (q18 : Oom.Miss true q19 → Oom.Miss true q20 → Oom.Miss true q21 → Oom.Miss true q22 → Oom.Miss true q24 → Oom.Miss true q25 → Oom.Miss true
                                                 (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 1428428571428571428571428571428571428428142857142857142856) q16 Oom.dotZ)) → False) => have q62 := (fun (q27 : Oom.Holds false q17) =>
                                                 have q32 := (Oom.fuse_pos _ _ _ _ _ _ q31 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q27 :);
                                                 have q36 := (Oom.fuse_pos _ _ _ _ _ _ q35 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q27 :); have q41 := (Oom.fuse_pos _ _ _ _ _ _ q40 (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q27 :); have q46 := (Oom.fuse_pos _ _ _ _ _ _ q45 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q27 :); have q51 := (Oom.fuse_pos _ _ _ _ _ _ q50 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _
                                                 (Oom.miss_neg true (Int.negSucc 0) rfl) q27 :); have q56 := (Oom.fuse_pos _ _ _ _ _ _ q55 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
                                                 (Int.negSucc 0) rfl) q27 :); have q61 := (Oom.fuse_pos _ _ _ _ _ _ q60 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q27 :);
                                                 (q18 q32 q36 q41 q46 q51 q56 q61 :) :); (Oom.pivot _ _ (fun (q26 : Oom.Miss false q17) => q15 q26) q62 :)
                                               have q67 := fun (q65 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q16 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                 (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q16 _ _ rfl) q65)
                                               have q68 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                               have q69 := Oom.fuse_left _ _ _ _ _ _ q68 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 q16 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                               have q72 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                               have q73 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q72)
                                               have q74 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                               have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                               have q77 := Oom.fuse_pos _ _ _ _ _ _ q76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q73
                                               have q78 := Oom.fuse_neg _ _ _ _ _ _ q71 rfl rfl rfl false false q77
                                               let q80 := Oom.L c.M
                                               let q81 := Oom.dot (Int.ofNat 28) Oom.dotU (Oom.dot (Int.ofNat 1) q80 q23)
                                               have q93 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 7)
                                               have q94 := Oom.fuse_both _ _ _ _ _ _ q93 q16 (Int.ofNat 1) (Int.negSucc 9998999999999999999999999999999999998996999999999999999999)
                                                 (Int.negSucc 1428428571428571428571428571428571428428142857142857142856) rfl
                                               have q95 := Oom.fuse_cancel _ _ _ _ _ _ q94 q80 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 0) (Int.ofNat 28) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 28))
                                               have q99 := fun (q79 : Oom.Miss true q19 → Oom.Miss true q20 → Oom.Miss true q21 → Oom.Miss true q22 → Oom.Miss true q81 → Oom.Miss true q24 → Oom.Miss true q25 → False) (q82 : Oom.Miss false
                                                 (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q80 (Oom.dot (Int.ofNat 1) q16 Oom.dotZ))) → False) (q83 : Oom.Miss true q19) (q84 : Oom.Miss true q20) (q85 : Oom.Miss true q21)
                                                 (q86 : Oom.Miss true q22) (q87 : Oom.Miss true q24) (q88 : Oom.Miss true q25) (q89 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot
                                                 (Int.negSucc 1428428571428571428571428571428571428428142857142857142856) q16 Oom.dotZ))) => have q91 := (fun (q90 : Oom.Miss true q81) => q79 q83 q84 q85 q86 q90 q87 q88 :); have q98 := (fun
                                                 (q92 : Oom.Holds true q81) => have q97 := (Oom.fuse_pos _ _ _ _ _ _ q96 rfl rfl rfl false _ q89 q92 :); (q82 q97 :) :); (Oom.pivot _ _ q91 q98 :)
                                               let q101 := Oom.V c.R0
                                               let q102 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q101 (Oom.dot (Int.negSucc 999999999999999999) q16 Oom.dotZ))
                                               let q104 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                                 (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000105000000000000009999999999999999999999999999999999999996) q101 Oom.dotZ)
                                               let q105 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q101 Oom.dotZ)
                                               let q106 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 105000000000000009999999999999999999999999999999999999996) q101 Oom.dotZ)
                                               let q107 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 3333333333333333333333333333333333332998) q101 Oom.dotZ)
                                               let q108 := Oom.dot (Int.ofNat 1) q80 Oom.dotZ
                                               let q109 := Oom.dot (Int.ofNat 28) Oom.dotU (Oom.dot (Int.negSucc 9998999999999999999999999999999999998996) q101 q108)
                                               let q110 := Oom.dot (Int.ofNat 21) Oom.dotU (Oom.dot (Int.negSucc 9998999999999999999999999999999999998996) q101 Oom.dotZ)
                                               have q120 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000105000000000000009999999999999999999999999999999999999997) (Int.ofNat 2)
                                               have q121 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000105000000000000009999999999999999999999999999999999999996999999999999999999)
                                               have q122 := Oom.fuse_right _ _ _ _ _ _ q120 q16 (Int.negSucc 999999999999999999)
                                                 (Int.negSucc 500000000000000000000000000000000000000000000000000000000000000000000052500000000000004999999999999999999999999999999999999998499999999999999999) q121
                                               have q123 := Oom.fuse_cancel _ _ _ _ _ _ q122 q101 (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000105000000000000009999999999999999999999999999999999999996)
                                                 (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 2))
                                               have q126 := Oom.fuse_right _ _ _ _ _ _ q33 q16 (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q127 := Oom.fuse_cancel _ _ _ _ _ _ q126 q101 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q130 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000009999999999999999999999999999999999999997) (Int.ofNat 1)
                                               have q131 := @Eq.refl ℤ (Int.negSucc 105000000000000009999999999999999999999999999999999999996999999999999999999)
                                               have q132 := Oom.fuse_right _ _ _ _ _ _ q130 q16 (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000009999999999999999999999999999999999999996999999999999999999) q131
                                               have q133 := Oom.fuse_cancel _ _ _ _ _ _ q132 q101 (Int.negSucc 105000000000000009999999999999999999999999999999999999996) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                               have q136 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3333333333333333333333333333333333332999) (Int.ofNat 4)
                                               have q137 := Oom.fuse_right _ _ _ _ _ _ q136 q16 (Int.negSucc 999999999999999999) (Int.negSucc 833333333333333333333333333333333333249749999999999999999) rfl
                                               have q138 := Oom.fuse_cancel _ _ _ _ _ _ q137 q101 (Int.negSucc 3333333333333333333333333333333333332998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 4))
                                               have q141 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9998999999999999999999999999999999998997) (Int.ofNat 1)
                                               have q142 := Oom.fuse_right _ _ _ _ _ _ q141 q16 (Int.negSucc 999999999999999999) (Int.negSucc 9998999999999999999999999999999999998996999999999999999999) rfl
                                               have q143 := Oom.fuse_left _ _ _ _ _ _ q142 q80 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q144 := Oom.fuse_cancel _ _ _ _ _ _ q143 q101 (Int.negSucc 9998999999999999999999999999999999998996) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.ofNat 28) (Int.ofNat 0) (Int.ofNat 28) rfl
                                               have q147 := Oom.fuse_cancel _ _ _ _ _ _ q142 q101 (Int.negSucc 9998999999999999999999999999999999998996) (Int.ofNat 1) rfl
                                               have q148 := Oom.fuse_both _ _ _ _ _ _ q147 Oom.dotU (Int.ofNat 21) (Int.ofNat 0) (Int.ofNat 21) (@Eq.refl ℤ (Int.ofNat 21))
                                               have q150 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999998996) (Int.ofNat 1)
                                               have q151 := Oom.fuse_right _ _ _ _ _ _ q150 q16 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999998995999999999999999999) rfl
                                               have q152 := Oom.fuse_cancel _ _ _ _ _ _ q151 q101 (Int.negSucc 9999999999999999999999999999999999998995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q153 := Oom.fuse_both _ _ _ _ _ _ q152 Oom.dotU (Int.ofNat 23) (Int.ofNat 0) (Int.ofNat 23) (@Eq.refl ℤ (Int.ofNat 23))
                                               have q157 := fun (q100 : Oom.Miss false q102 → False)
                                                 (q103 : Oom.Miss true q104 → Oom.Miss true q105 → Oom.Miss true q106 → Oom.Miss true q107 → Oom.Miss true q109 → Oom.Miss true q110 → Oom.Miss true (Oom.dot (Int.ofNat 23) Oom.dotU (Oom.dot
                                                 (Int.negSucc 9999999999999999999999999999999999998995) q101 Oom.dotZ)) → False) (q111 : Oom.Miss true q19) (q112 : Oom.Miss true q20) (q113 : Oom.Miss true q21) (q114 : Oom.Miss true q22)
                                                 (q115 : Oom.Miss true q81) (q116 : Oom.Miss true q24) (q117 : Oom.Miss true q25) => have q155 := (fun (q119 : Oom.Holds false q102) =>
                                                 have q125 := (Oom.fuse_pos _ _ _ _ _ _ q124 rfl rfl rfl true _ q111 q119 :); have q129 := (Oom.fuse_pos _ _ _ _ _ _ q128 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) true _ q112 q119 :); have q135 := (Oom.fuse_pos _ _ _ _ _ _ q134 rfl rfl rfl true _ q113 q119 :);
                                                 have q140 := (Oom.fuse_pos _ _ _ _ _ _ q139 rfl rfl rfl true _ q114 q119 :); have q146 := (Oom.fuse_pos _ _ _ _ _ _ q145 rfl rfl rfl true _ q115 q119 :);
                                                 have q149 := (Oom.fuse_pos _ _ _ _ _ _ q148 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q116 q119 :);
                                                 have q154 := (Oom.fuse_pos _ _ _ _ _ _ q153 rfl rfl rfl true _ q117 q119 :); (q103 q125 q129 q135 q140 q146 q149 q154 :) :);
                                                 (Oom.pivot _ _ (fun (q118 : Oom.Miss false q102) => q100 q118) q155 :)
                                               let q159 := Oom.V (shield 1000000000000000000 * c.M)
                                               have q161 := fun (q158 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q101 (Oom.dot (Int.negSucc 0) q159 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q159 q101 _ _ rfl) q158)
                                               have q162 := Oom.fuse_right _ _ _ _ _ _ q68 q16 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                               have q163 := Oom.fuse_left _ _ _ _ _ _ q162 q159 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q164 := Oom.fuse_cancel _ _ _ _ _ _ q163 q101 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q166 := Oom.fuse_cancel _ _ _ _ _ _ q74 q16 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                               have q167 := Oom.fuse_cancel _ _ _ _ _ _ q166 q159 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q168 := Oom.fuse_both _ _ _ _ _ _ q167 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q169 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q159 (Oom.dot (Int.negSucc 999999999999999999) q16 Oom.dotZ)))
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                               have q170 := Oom.fuse_pos _ _ _ _ _ _ q168 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q169
                                               have q171 := Oom.fuse_neg _ _ _ _ _ _ q165 rfl rfl rfl false false q170
                                               let q173 := Oom.L c.R0
                                               let q174 := Oom.dot (Int.ofNat 23) Oom.dotU (Oom.dot (Int.ofNat 1) q173 (Oom.dot (Int.negSucc 9999999999999999999999999999999999998996) q101 Oom.dotZ))
                                               have q186 := Oom.fuse_both _ _ _ _ _ _ q74 q101 (Int.ofNat 1) (Int.negSucc 9999999999999999999999999999999999998996) (Int.negSucc 9999999999999999999999999999999999998995) rfl
                                               have q187 := Oom.fuse_cancel _ _ _ _ _ _ q186 q173 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q188 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.ofNat 0) (Int.ofNat 23) (Int.ofNat 23) (@Eq.refl ℤ (Int.ofNat 23))
                                               have q191 := fun (q172 : Oom.Miss true q104 → Oom.Miss true q105 → Oom.Miss true q106 → Oom.Miss true q107 → Oom.Miss true q174 → Oom.Miss true q109 → Oom.Miss true q110 → False)
                                                 (q175 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q173 (Oom.dot (Int.ofNat 1) q101 Oom.dotZ))) → False) (q176 : Oom.Miss true q104) (q177 : Oom.Miss true q105)
                                                 (q178 : Oom.Miss true q106) (q179 : Oom.Miss true q107) (q180 : Oom.Miss true q109) (q181 : Oom.Miss true q110) (q182 : Oom.Miss true (Oom.dot (Int.ofNat 23) Oom.dotU (Oom.dot
                                                 (Int.negSucc 9999999999999999999999999999999999998995) q101 Oom.dotZ))) => have q184 := (fun (q183 : Oom.Miss true q174) => q172 q176 q177 q178 q179 q183 q180 q181 :); have q190 := (fun
                                                 (q185 : Oom.Holds true q174) => have q189 := (Oom.fuse_pos _ _ _ _ _ _ q188 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q182 q185 :); (q175 q189 :) :);
                                                 (Oom.pivot _ _ q184 q190 :)
                                               let q193 := Oom.V c.dS
                                               let q194 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q193 (Oom.dot (Int.negSucc 999999999999999999999999999999999999) q101 Oom.dotZ))
                                               let q196 := Oom.dot (Int.ofNat 3) q101 Oom.dotZ
                                               let q197 := Oom.dot (Int.negSucc 105000000000000009999) q193 q196
                                               let q198 := Oom.dot (Int.ofNat 3) Oom.dotU q197
                                               let q199 := Oom.dot (Int.ofNat 1003) q101 Oom.dotZ
                                               let q200 := Oom.dot (Int.negSucc 9999) q193 q199
                                               let q201 := Oom.dot (Int.ofNat 12) Oom.dotU q200
                                               let q202 := Oom.dot (Int.ofNat 23) Oom.dotU (Oom.dot (Int.negSucc 9999) q193 (Oom.dot (Int.ofNat 1) q173 q199))
                                               let q203 := Oom.dot (Int.ofNat 28) Oom.dotU (Oom.dot (Int.negSucc 9998) q193 (Oom.dot (Int.ofNat 1003) q101 q108))
                                               let q204 := Oom.dot (Int.ofNat 21) Oom.dotU (Oom.dot (Int.negSucc 9998) q193 q199)
                                               have q214 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000105000000000000010000) (Int.ofNat 1)
                                               have q215 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000105000000000000009999999999999999999999999999999999999996)
                                               have q216 := Oom.fuse_both _ _ _ _ _ _ q214 q101 (Int.ofNat 3) (Int.negSucc 999999999999999999999999999999999999)
                                                 (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000105000000000000009999999999999999999999999999999999999996) q215
                                               have q217 := Oom.fuse_cancel _ _ _ _ _ _ q216 q193 (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000105000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ
                                                 (Int.ofNat 0))
                                               have q218 := Oom.fuse_both _ _ _ _ _ _ q217 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                               have q220 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000)
                                               have q221 := Oom.fuse_right _ _ _ _ _ _ q220 q101 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
                                               have q222 := Oom.fuse_cancel _ _ _ _ _ _ q221 q193 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q223 := Oom.fuse_both _ _ _ _ _ _ q222 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q225 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000010000) (Int.ofNat 1)
                                               have q226 := Oom.fuse_both _ _ _ _ _ _ q225 q101 (Int.ofNat 3) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 105000000000000009999999999999999999999999999999999999996) rfl
                                               have q227 := Oom.fuse_cancel _ _ _ _ _ _ q226 q193 (Int.negSucc 105000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q228 := Oom.fuse_both _ _ _ _ _ _ q227 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                               have q230 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 3)
                                               have q231 := Oom.fuse_both _ _ _ _ _ _ q230 q101 (Int.ofNat 1003) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 3333333333333333333333333333333333332998) rfl
                                               have q232 := Oom.fuse_cancel _ _ _ _ _ _ q231 q193 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                               have q233 := Oom.fuse_both _ _ _ _ _ _ q232 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 12))
                                               have q235 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                                               have q236 := Oom.fuse_both _ _ _ _ _ _ q235 q101 (Int.ofNat 1003) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999998996) rfl
                                               have q237 := Oom.fuse_left _ _ _ _ _ _ q236 q173 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q238 := Oom.fuse_cancel _ _ _ _ _ _ q237 q193 (Int.negSucc 9999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q239 := Oom.fuse_both _ _ _ _ _ _ q238 Oom.dotU (Int.ofNat 23) (Int.ofNat 0) (Int.ofNat 23) rfl
                                               have q241 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999) (Int.ofNat 1)
                                               have q242 := Oom.fuse_left _ _ _ _ _ _ q241 q80 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q243 := Oom.fuse_both _ _ _ _ _ _ q242 q101 (Int.ofNat 1003) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9998999999999999999999999999999999998996) rfl
                                               have q244 := Oom.fuse_cancel _ _ _ _ _ _ q243 q193 (Int.negSucc 9998) (Int.ofNat 1) rfl
                                               have q245 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.ofNat 28) (Int.ofNat 0) (Int.ofNat 28) rfl
                                               have q247 := Oom.fuse_both _ _ _ _ _ _ q241 q101 (Int.ofNat 1003) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9998999999999999999999999999999999998996) rfl
                                               have q248 := Oom.fuse_cancel _ _ _ _ _ _ q247 q193 (Int.negSucc 9998) (Int.ofNat 1) rfl
                                               have q249 := Oom.fuse_both _ _ _ _ _ _ q248 Oom.dotU (Int.ofNat 21) (Int.ofNat 0) (Int.ofNat 21) (@Eq.refl ℤ (Int.ofNat 21))
                                               have q253 := fun (q192 : Oom.Miss false q194 → False) (q195 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                                 (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000105000000000000009999) q193 q196)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                 (Int.negSucc 0) q193 Oom.dotZ)) → Oom.Miss true q198 → Oom.Miss true q201 → Oom.Miss true q202 → Oom.Miss true q203 → Oom.Miss true q204 → False) (q205 : Oom.Miss true q104)
                                                 (q206 : Oom.Miss true q105) (q207 : Oom.Miss true q106) (q208 : Oom.Miss true q107) (q209 : Oom.Miss true q174) (q210 : Oom.Miss true q109) (q211 : Oom.Miss true q110) => have q251 := (fun
                                                 (q213 : Oom.Holds false q194) => have q219 := (Oom.fuse_pos _ _ _ _ _ _ q218 rfl rfl rfl true _ q205 q213 :); have q224 := (Oom.fuse_pos _ _ _ _ _ _ q223 rfl rfl rfl true _ q206 q213 :);
                                                 have q229 := (Oom.fuse_pos _ _ _ _ _ _ q228 rfl rfl rfl true _ q207 q213 :); have q234 := (Oom.fuse_pos _ _ _ _ _ _ q233 rfl rfl rfl true _ q208 q213 :);
                                                 have q240 := (Oom.fuse_pos _ _ _ _ _ _ q239 rfl rfl rfl true _ q209 q213 :); have q246 := (Oom.fuse_pos _ _ _ _ _ _ q245 rfl rfl rfl true _ q210 q213 :);
                                                 have q250 := (Oom.fuse_pos _ _ _ _ _ _ q249 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q211 q213 :); (q195 q219 q224 q229 q234 q240 q246 q250 :) :);
                                                 (Oom.pivot _ _ (fun (q212 : Oom.Miss false q194) => q192 q212) q251 :)
                                               let q255 := Oom.V (shield 1000000000000000000 * c.R)
                                               have q257 := fun (q254 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q193 (Oom.dot (Int.negSucc 0) q255 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q255 q193 _ _ rfl) q254)
                                               have q258 := Oom.fuse_right _ _ _ _ _ _ q68 q101 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                               have q259 := Oom.fuse_left _ _ _ _ _ _ q258 q255 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q260 := Oom.fuse_cancel _ _ _ _ _ _ q259 q193 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q261 := Oom.fuse_both _ _ _ _ _ _ q260 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q262 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                               have q263 := Oom.fuse_right _ _ _ _ _ _ q262 q101 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                               have q264 := Oom.fuse_left _ _ _ _ _ _ q263 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q265 := Oom.fuse_cancel _ _ _ _ _ _ q264 q255 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               let q268 := Oom.V (shield 1000000000000000000 * c.R0)
                                               have q270 := fun (q267 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q268 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q268 _ _ _ rfl) q267)
                                               have q271 := Oom.fuse_right _ _ _ _ _ _ q68 q101 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                               have q272 := Oom.fuse_left _ _ _ _ _ _ q271 q268 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q273 := Oom.fuse_cancel _ _ _ _ _ _ q272 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q274 := Oom.fuse_both _ _ _ _ _ _ q273 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q275 := Oom.fuse_cancel _ _ _ _ _ _ q74 q101 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                               have q276 := Oom.fuse_cancel _ _ _ _ _ _ q275 q268 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q277 := Oom.fuse_both _ _ _ _ _ _ q276 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q278 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q268 (Oom.dot (Int.negSucc 999999999999999999) q101 Oom.dotZ)))
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                               have q279 := Oom.fuse_pos _ _ _ _ _ _ q277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q278
                                               have q280 := Oom.fuse_neg _ _ _ _ _ _ q274 rfl rfl rfl false false q279
                                               have q281 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q270 q280)
                                               have q282 := Oom.fuse_cancel _ _ _ _ _ _ q275 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q284 := Oom.fuse_pos _ _ _ _ _ _ q283 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q281
                                               have q285 := Oom.fuse_neg _ _ _ _ _ _ q266 rfl rfl rfl false false q284
                                               have q286 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q255 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q285
                                               have q287 := Oom.fuse_cancel _ _ _ _ _ _ q74 q101 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                               have q288 := Oom.fuse_cancel _ _ _ _ _ _ q287 q255 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q289 := Oom.fuse_both _ _ _ _ _ _ q288 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q290 := Oom.fuse_pos _ _ _ _ _ _ q289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q286)
                                               have q291 := Oom.fuse_neg _ _ _ _ _ _ q261 rfl rfl rfl false false q290
                                               let q293 := 2 ^ f.bits
                                               let q294 := Oom.V q293
                                               let q295 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q294 (Oom.dot
                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q193 Oom.dotZ))
                                               have q306 := Oom.fuse_left _ _ _ _ _ _ q74 q101 (Int.ofNat 3) (Int.ofNat 3) rfl
                                               have q307 := Oom.fuse_both _ _ _ _ _ _ q306 q193 (Int.negSucc 105000000000000009999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000105000000000000009999) rfl
                                               have q308 := Oom.fuse_cancel _ _ _ _ _ _ q307 q294 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q309 := Oom.fuse_both _ _ _ _ _ _ q308 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                               have q311 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000105000000000000010000)
                                               have q312 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000105000000000000009999)
                                               have q313 := Oom.fuse_both _ _ _ _ _ _ q311 q193 (Int.negSucc 105000000000000009999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                 (Int.negSucc 0) q312
                                               have q314 := Oom.fuse_cancel _ _ _ _ _ _ q313 q294 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q315 := Oom.fuse_both _ _ _ _ _ _ q314 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q319 := fun (q292 : Oom.Miss false q295 → False) (q296 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q294 q197)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU
                                                 (Oom.dot (Int.negSucc 0) q294 (Oom.dot
                                                 (Int.negSucc 105000000000000009999) q193 Oom.dotZ))) → Oom.Miss true q198 → Oom.Miss true q201 → Oom.Miss true q202 → Oom.Miss true q203 → Oom.Miss true q204 → False) (q297 : Oom.Miss true
                                                 (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000105000000000000009999) q193 q196))) (q298 : Oom.Miss true (Oom.dot
                                                 (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q193 Oom.dotZ))) (q299 : Oom.Miss true q198) (q300 : Oom.Miss true q201) (q301 : Oom.Miss true q202) (q302 : Oom.Miss true q203)
                                                 (q303 : Oom.Miss true q204) => have q317 := (fun (q305 : Oom.Holds false q295) => have q310 := (Oom.fuse_pos _ _ _ _ _ _ q309 rfl rfl rfl true _ q297 q305 :);
                                                 have q316 := (Oom.fuse_pos _ _ _ _ _ _ q315 rfl rfl rfl true _ q298 q305 :); (q296 q310 q316 q299 q300 q301 q302 q303 :) :);
                                                 (Oom.pivot _ _ (fun (q304 : Oom.Miss false q295) => q292 q304) q317 :)
                                               let q321 := Oom.V c.S
                                               let q322 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q321 (Oom.dot (Int.negSucc 999999999999999999) q193 Oom.dotZ))
                                               let q324 := Oom.dot (Int.ofNat 1) q294 Oom.dotZ
                                               have q328 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                               have q329 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                               have q330 := Oom.fuse_right _ _ _ _ _ _ q328 q193 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q329
                                               have q331 := Oom.fuse_left _ _ _ _ _ _ q330 q294 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q332 := Oom.fuse_cancel _ _ _ _ _ _ q331 q321 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q333 := Oom.fuse_both _ _ _ _ _ _ q332 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q337 := fun (q320 : Oom.Miss false q322 → False) (q323 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q321 q324)) → False) (q325 : Oom.Miss false q295) => have q335 := (fun (q327 : Oom.Holds false q322) =>
                                                 have q334 := (Oom.fuse_pos _ _ _ _ _ _ q333 rfl rfl rfl false _ q325 q327 :); (q323 q334 :) :); (Oom.pivot _ _ (fun (q326 : Oom.Miss false q322) => q320 q326) q335 :)
                                               let q339 := Oom.V (shield 1000000000000000000 * c.dS)
                                               have q341 := fun (q338 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q321 (Oom.dot (Int.negSucc 0) q339 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q339 q321 _ _ rfl) q338)
                                               have q342 := Oom.fuse_right _ _ _ _ _ _ q68 q193 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                               have q343 := Oom.fuse_left _ _ _ _ _ _ q342 q339 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q344 := Oom.fuse_cancel _ _ _ _ _ _ q343 q321 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q345 := Oom.fuse_both _ _ _ _ _ _ q344 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q346 := Oom.fuse_cancel _ _ _ _ _ _ q74 q193 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                               have q347 := Oom.fuse_cancel _ _ _ _ _ _ q346 q339 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q348 := Oom.fuse_both _ _ _ _ _ _ q347 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q349 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q339 (Oom.dot (Int.negSucc 999999999999999999) q193 Oom.dotZ)))
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                               have q350 := Oom.fuse_pos _ _ _ _ _ _ q348 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q349
                                               have q351 := Oom.fuse_neg _ _ _ _ _ _ q345 rfl rfl rfl false false q350
                                               let q353 := Oom.V c.dp
                                               let q354 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q353 (Oom.dot (Int.negSucc 999999999999999999) q321 Oom.dotZ))
                                               have q359 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                               have q360 := Oom.fuse_left _ _ _ _ _ _ q359 q294 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q361 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                               have q362 := Oom.fuse_right _ _ _ _ _ _ q360 q321 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q361
                                               have q363 := Oom.fuse_cancel _ _ _ _ _ _ q362 q353 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q364 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q368 := fun (q352 : Oom.Miss false q354 → False) (q355 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999) q353 q324)) → False) (q356 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q321 q324))) => have q366 := (fun (q358 : Oom.Holds false q354) =>
                                                 have q365 := (Oom.fuse_pos _ _ _ _ _ _ q364 rfl rfl rfl false _ q356 q358 :); (q355 q365 :) :); (Oom.pivot _ _ (fun (q357 : Oom.Miss false q354) => q352 q357) q366 :)
                                               let q370 := Oom.V (shield 1000000000000000000 * c.S)
                                               have q372 := fun (q369 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q353 (Oom.dot (Int.negSucc 0) q370 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q370 q353 _ _ rfl) q369)
                                               have q373 := Oom.fuse_right _ _ _ _ _ _ q68 q321 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                               have q374 := Oom.fuse_left _ _ _ _ _ _ q373 q370 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q375 := Oom.fuse_cancel _ _ _ _ _ _ q374 q353 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q376 := Oom.fuse_both _ _ _ _ _ _ q375 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q377 := Oom.fuse_cancel _ _ _ _ _ _ q74 q321 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                               have q378 := Oom.fuse_cancel _ _ _ _ _ _ q377 q370 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q379 := Oom.fuse_both _ _ _ _ _ _ q378 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q380 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q370 (Oom.dot (Int.negSucc 999999999999999999) q321 Oom.dotZ)))
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                               have q381 := Oom.fuse_pos _ _ _ _ _ _ q379 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q380
                                               have q382 := Oom.fuse_neg _ _ _ _ _ _ q376 rfl rfl rfl false false q381
                                               let q384 := Oom.V c.s
                                               let q385 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q384 (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999) q353 Oom.dotZ))
                                               have q390 := Oom.fuse_left _ _ _ _ _ _ q74 q294 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q391 := Oom.fuse_right _ _ _ _ _ _ q390 q353 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                               have q392 := Oom.fuse_cancel _ _ _ _ _ _ q391 q384 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q393 := Oom.fuse_both _ _ _ _ _ _ q392 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q397 := fun (q383 : Oom.Miss false q385 → False) (q386 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q384 q324)) → False) (q387 : Oom.Miss false (Oom.dot
                                                 (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999) q353 q324))) => have q395 := (fun (q389 : Oom.Holds false q385) =>
                                                 have q394 := (Oom.fuse_pos _ _ _ _ _ _ q393 rfl rfl rfl false _ q387 q389 :); (q386 q394 :) :); (Oom.pivot _ _ (fun (q388 : Oom.Miss false q385) => q383 q388) q395 :)
                                               let q399 := Oom.V (shield 1000000000000000000 * c.dT)
                                               have q401 := fun (q398 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q384 (Oom.dot (Int.negSucc 0) q399 Oom.dotZ)))) => Oom.Laws.V_le _ _ (s_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q399 q384 _ _ rfl) q398)
                                               have q402 := Oom.fuse_right _ _ _ _ _ _ q68 q353 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                               have q403 := Oom.fuse_left _ _ _ _ _ _ q402 q399 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q404 := Oom.fuse_cancel _ _ _ _ _ _ q403 q384 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q405 := Oom.fuse_both _ _ _ _ _ _ q404 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q406 := Oom.fuse_right _ _ _ _ _ _ q262 q353 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                               have q407 := Oom.fuse_left _ _ _ _ _ _ q406 (Oom.V c.dT) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                               have q408 := Oom.fuse_cancel _ _ _ _ _ _ q407 q399 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q409 := Oom.fuse_both _ _ _ _ _ _ q408 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q411 := Oom.V (shield 1000000000000000000 * c.dJ)
                                               have q413 := fun (q410 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dT) (Oom.dot (Int.negSucc 0) q411 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q411 _ _ _ rfl) q410)
                                               have q414 := Oom.fuse_right _ _ _ _ _ _ q68 q353 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                               have q415 := Oom.fuse_left _ _ _ _ _ _ q414 q411 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q416 := Oom.fuse_cancel _ _ _ _ _ _ q415 (Oom.V c.dT) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q417 := Oom.fuse_both _ _ _ _ _ _ q416 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q418 := Oom.fuse_right _ _ _ _ _ _ q262 q353 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                               have q419 := Oom.fuse_left _ _ _ _ _ _ q418 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q420 := Oom.fuse_cancel _ _ _ _ _ _ q419 q411 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q421 := Oom.fuse_both _ _ _ _ _ _ q420 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q423 := Oom.V (shield 1000000000000000000 * c.dp)
                                               have q425 := fun (q422 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) q423 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q423 _ _ _ rfl) q422)
                                               have q426 := Oom.fuse_right _ _ _ _ _ _ q68 q353 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                               have q427 := Oom.fuse_left _ _ _ _ _ _ q426 q423 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q428 := Oom.fuse_cancel _ _ _ _ _ _ q427 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q429 := Oom.fuse_both _ _ _ _ _ _ q428 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q430 := Oom.fuse_cancel _ _ _ _ _ _ q74 q353 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                               have q431 := Oom.fuse_cancel _ _ _ _ _ _ q430 q423 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q432 := Oom.fuse_both _ _ _ _ _ _ q431 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q433 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q423 (Oom.dot (Int.negSucc 999999999999999999) q353 Oom.dotZ)))
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                               have q434 := Oom.fuse_pos _ _ _ _ _ _ q432 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q433
                                               have q435 := Oom.fuse_neg _ _ _ _ _ _ q429 rfl rfl rfl false false q434
                                               have q436 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q425 q435)
                                               have q437 := Oom.fuse_cancel _ _ _ _ _ _ q430 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q438 := Oom.fuse_both _ _ _ _ _ _ q437 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q439 := Oom.fuse_pos _ _ _ _ _ _ q438 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q436
                                               have q440 := Oom.fuse_neg _ _ _ _ _ _ q421 rfl rfl rfl false false q439
                                               have q441 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q411 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q440
                                               have q442 := Oom.fuse_cancel _ _ _ _ _ _ q74 q353 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                               have q443 := Oom.fuse_cancel _ _ _ _ _ _ q442 q411 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q444 := Oom.fuse_both _ _ _ _ _ _ q443 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q445 := Oom.fuse_pos _ _ _ _ _ _ q444 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q441)
                                               have q446 := Oom.fuse_neg _ _ _ _ _ _ q417 rfl rfl rfl false false q445
                                               have q447 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q413 q446)
                                               have q448 := Oom.fuse_cancel _ _ _ _ _ _ q442 (Oom.V c.dT) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q449 := Oom.fuse_both _ _ _ _ _ _ q448 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q450 := Oom.fuse_pos _ _ _ _ _ _ q449 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q447
                                               have q451 := Oom.fuse_neg _ _ _ _ _ _ q409 rfl rfl rfl false false q450
                                               have q452 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q399 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dT) Oom.dotZ)))) _
                                                 (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q451
                                               have q453 := Oom.fuse_cancel _ _ _ _ _ _ q74 q353 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                               have q454 := Oom.fuse_cancel _ _ _ _ _ _ q453 q399 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q455 := Oom.fuse_both _ _ _ _ _ _ q454 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q456 := Oom.fuse_pos _ _ _ _ _ _ q455 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q452)
                                               have q457 := Oom.fuse_neg _ _ _ _ _ _ q405 rfl rfl rfl false false q456
                                               let q459 := Oom.V f.d
                                               let q460 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q459 (Oom.dot (Int.negSucc 0) q384 Oom.dotZ))
                                               have q465 := Oom.fuse_right _ _ _ _ _ _ q390 q384 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q466 := Oom.fuse_cancel _ _ _ _ _ _ q465 q459 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q467 := Oom.fuse_both _ _ _ _ _ _ q466 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q471 := fun (q458 : Oom.Miss false q460 → False) (q461 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q459 q324)) → False) (q462 : Oom.Miss false (Oom.dot
                                                 (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q384 q324))) => have q469 := (fun (q464 : Oom.Holds false q460) => have q468 := (Oom.fuse_pos _ _ _ _ _ _ q467 (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q462 q464 :); (q461 q468 :) :); (Oom.pivot _ _ (fun (q463 : Oom.Miss false q460) => q458 q463) q469 :)
                                               have q474 := fun (q472 : Oom.Miss false q460) => Oom.Laws.V_le _ _ (@Focus.d_low c f) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q384 q459 _ _ rfl) q472)
                                               have q475 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (@Focus.binary c f))
                                               have q476 := Oom.combine _ _ _ q397 (Oom.FM.Forward.lift1 _ _ q401 q457) (Oom.combine _ _ _ q471 q474 q475)
                                               have q477 := Oom.combine _ _ _ q368 (Oom.FM.Forward.lift1 _ _ q372 q382) q476
                                               have q478 := Oom.combine _ _ _ q337 (Oom.FM.Forward.lift1 _ _ q341 q351) q477
                                               let q481 := Oom.dot (Int.negSucc 9999) q193 q196
                                               let q482 := Oom.dot (Int.negSucc 0) q294 q481
                                               let q483 := Oom.dot (Int.negSucc 0) q294 (Oom.dot (Int.negSucc 9999) q193 Oom.dotZ)
                                               have q493 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105) (Int.ofNat 1)
                                               have q494 := Oom.fuse_left _ _ _ _ _ _ q493 q101 (Int.ofNat 3) (Int.ofNat 3) rfl
                                               have q495 := Oom.fuse_both _ _ _ _ _ _ q494 q193 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000009999) rfl
                                               have q496 := Oom.fuse_left _ _ _ _ _ _ q495 q294 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q497 := Oom.fuse_cancel _ _ _ _ _ _ q496 q321 (Int.negSucc 104) (Int.ofNat 1) rfl
                                               have q498 := Oom.fuse_both _ _ _ _ _ _ q497 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                                               have q500 := Oom.fuse_both _ _ _ _ _ _ q493 q193 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000009999) rfl
                                               have q501 := Oom.fuse_left _ _ _ _ _ _ q500 q294 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q502 := Oom.fuse_cancel _ _ _ _ _ _ q501 q321 (Int.negSucc 104) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q503 := Oom.fuse_both _ _ _ _ _ _ q502 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q508 := fun (q479 : Oom.Miss false q322 → False) (q480 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 104) q321 q482)) → Oom.Miss true (Oom.dot
                                                 (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 104) q321 q483)) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
                                                 (Int.negSucc 104) q321 q481)) → Oom.Miss true q201 → Oom.Miss true q202 → Oom.Miss true q203 → Oom.Miss true q204 → False) (q484 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                                 (Int.negSucc 0) q294 q197))) (q485 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q294 (Oom.dot (Int.negSucc 105000000000000009999) q193 Oom.dotZ))))
                                                 (q486 : Oom.Miss true q198) (q487 : Oom.Miss true q201) (q488 : Oom.Miss true q202) (q489 : Oom.Miss true q203) (q490 : Oom.Miss true q204) => have q506 := (fun
                                                 (q492 : Oom.Holds false q322) => have q499 := (Oom.fuse_pos _ _ _ _ _ _ q498 rfl rfl rfl true _ q484 q492 :); have q504 := (Oom.fuse_pos _ _ _ _ _ _ q503 rfl rfl rfl true _ q485 q492 :);
                                                 (q480 q499 q504 (@Oom.fuse_pos _ _ _ _ q322 q198 (@Oom.fuse_both _ _ _ _ _ q197 (@Oom.fuse_cancel _ _ _ q481 _ q197 q495 q321 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                                                 (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q486 q492) q487 q488 q489 q490 :) :); (Oom.pivot _ _ (fun (q491 : Oom.Miss false q322) => q479 q491) q506 :)
                                               let q510 := Oom.V f.bits
                                               let q511 := Oom.dot (Int.negSucc 0) q321 Oom.dotZ
                                               let q512 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q510 q511)
                                               let q514 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q510 (Oom.dot (Int.negSucc 103) q321 q482))
                                               let q515 := Oom.dot (Int.negSucc 0) q510 (Oom.dot (Int.negSucc 103) q321 q483)
                                               let q516 := Oom.dot (Int.ofNat 0) Oom.dotU q515
                                               let q517 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q510 (Oom.dot (Int.negSucc 103) q321 q481))
                                               have q527 := Oom.fuse_left _ _ _ _ _ _ q306 q193 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                               have q528 := Oom.fuse_left _ _ _ _ _ _ q527 q294 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q529 := Oom.fuse_both _ _ _ _ _ _ q528 q321 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
                                               have q530 := Oom.fuse_cancel _ _ _ _ _ _ q529 q510 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q531 := Oom.fuse_both _ _ _ _ _ _ q530 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                                               have q533 := Oom.fuse_left _ _ _ _ _ _ q74 q193 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                               have q534 := Oom.fuse_left _ _ _ _ _ _ q533 q294 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q535 := Oom.fuse_both _ _ _ _ _ _ q534 q321 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
                                               have q536 := Oom.fuse_cancel _ _ _ _ _ _ q535 q510 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q537 := Oom.fuse_both _ _ _ _ _ _ q536 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q539 := Oom.fuse_both _ _ _ _ _ _ q527 q321 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
                                               have q540 := Oom.fuse_cancel _ _ _ _ _ _ q539 q510 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q541 := Oom.fuse_both _ _ _ _ _ _ q540 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                               have q545 := fun (q509 : Oom.Miss false q512 → False)
                                                 (q513 : Oom.Miss true q514 → Oom.Miss true q516 → Oom.Miss true q517 → Oom.Miss true q201 → Oom.Miss true q202 → Oom.Miss true q203 → Oom.Miss true q204 → False) (q518 : Oom.Miss true
                                                 (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 104) q321 q482))) (q519 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 104) q321 q483))) (q520 : Oom.Miss true
                                                 (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 104) q321 q481))) (q521 : Oom.Miss true q201) (q522 : Oom.Miss true q202) (q523 : Oom.Miss true q203) (q524 : Oom.Miss true q204) =>
                                                 have q543 := (fun (q526 : Oom.Holds false q512) => have q532 := (Oom.fuse_pos _ _ _ _ _ _ q531 rfl rfl rfl true _ q518 q526 :);
                                                 have q538 := (Oom.fuse_pos _ _ _ _ _ _ q537 rfl rfl rfl true _ q519 q526 :); have q542 := (Oom.fuse_pos _ _ _ _ _ _ q541 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) true _ q520 q526 :); (q513 q532 q538 q542 q521 q522 q523 q524 :) :); (Oom.pivot _ _ (fun (q525 : Oom.Miss false q512) => q509 q525) q543 :)
                                               let q547 := Oom.L c.s
                                               let q548 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q547 q511)
                                               have q553 := Oom.fuse_right _ _ _ _ _ _ q74 q321 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q554 := Oom.fuse_left _ _ _ _ _ _ q553 q510 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q555 := Oom.fuse_cancel _ _ _ _ _ _ q554 q547 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q556 := Oom.fuse_both _ _ _ _ _ _ q555 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q560 := fun (q546 : Oom.Miss false q548 → False) (q549 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q547 (Oom.dot (Int.ofNat 1) q510 Oom.dotZ))) → False)
                                                 (q550 : Oom.Miss false q512) => have q558 := (fun (q552 : Oom.Holds false q548) => have q557 := (Oom.fuse_pos _ _ _ _ _ _ q556 rfl rfl rfl false _ q550 q552 :); (q549 q557 :) :);
                                                 (Oom.pivot _ _ (fun (q551 : Oom.Miss false q548) => q546 q551) q558 :)
                                               let q562 := Oom.L (2 ^ c.S)
                                               have q564 := fun (q561 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q547 (Oom.dot (Int.negSucc 0) q562 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                 (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q562 q547 _ _ rfl) q561)
                                               have q565 := Oom.fuse_right _ _ _ _ _ _ q68 q321 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q566 := Oom.fuse_left _ _ _ _ _ _ q565 q562 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q567 := Oom.fuse_cancel _ _ _ _ _ _ q566 q547 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q568 := Oom.fuse_both _ _ _ _ _ _ q567 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q569 := Oom.fuse_cancel _ _ _ _ _ _ q74 q321 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q570 := Oom.fuse_cancel _ _ _ _ _ _ q569 q562 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q571 := Oom.fuse_both _ _ _ _ _ _ q570 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q572 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q562 q511)) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S)))
                                               have q573 := Oom.fuse_pos _ _ _ _ _ _ q571 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q572
                                               have q574 := Oom.fuse_neg _ _ _ _ _ _ q568 rfl rfl rfl false false q573
                                               let q576 := Oom.L f.d
                                               let q577 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q576 (Oom.dot (Int.negSucc 0) q547 Oom.dotZ))
                                               have q582 := Oom.fuse_left _ _ _ _ _ _ q74 q510 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q583 := Oom.fuse_right _ _ _ _ _ _ q582 q547 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q584 := Oom.fuse_cancel _ _ _ _ _ _ q583 q576 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q585 := Oom.fuse_both _ _ _ _ _ _ q584 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q589 := fun (q575 : Oom.Miss false q577 → False) (q578 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q576 (Oom.dot (Int.ofNat 1) q510 Oom.dotZ))) → False)
                                                 (q579 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q547 (Oom.dot (Int.ofNat 1) q510 Oom.dotZ)))) => have q587 := (fun (q581 : Oom.Holds false q577) =>
                                                 have q586 := (Oom.fuse_pos _ _ _ _ _ _ q585 rfl rfl rfl false _ q579 q581 :); (q578 q586 :) :); (Oom.pivot _ _ (fun (q580 : Oom.Miss false q577) => q575 q580) q587 :)
                                               have q592 := fun (q590 : Oom.Miss false q577) => Oom.Laws.L_leRow _ _ (@Focus.d_low c f) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q547 q576 _ _ rfl) q590)
                                               have q593 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.binary c f))
                                               have q594 := Oom.fuse_right _ _ _ _ _ _ q68 q510 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               let q595 := Oom.L q293
                                               have q596 := Oom.fuse_left _ _ _ _ _ _ q594 q595 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q597 := Oom.fuse_cancel _ _ _ _ _ _ q596 q576 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q598 := Oom.fuse_both _ _ _ _ _ _ q597 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q599 := Oom.fuse_cancel _ _ _ _ _ _ q74 q510 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q600 := Oom.fuse_cancel _ _ _ _ _ _ q599 q595 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q601 := Oom.fuse_both _ _ _ _ _ _ q600 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q602 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q595 (Oom.dot (Int.ofNat 1) q510 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q293))
                                               have q603 := Oom.fuse_pos _ _ _ _ _ _ q601 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q602
                                               have q604 := Oom.fuse_neg _ _ _ _ _ _ q598 rfl rfl rfl false false q603
                                               have q605 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q576 (Oom.dot (Int.ofNat 1) q595 Oom.dotZ)))) _ q593 q604
                                               have q606 := Oom.combine _ _ _ q560 (Oom.FM.Forward.lift1 _ _ q564 q574) (Oom.combine _ _ _ q589 q592 q605)
                                               have q620 := Oom.fuse_left _ _ _ _ _ _ q74 q101 (Int.ofNat 1003) (Int.ofNat 1003) rfl
                                               have q621 := Oom.fuse_left _ _ _ _ _ _ q620 q193 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                               have q622 := Oom.fuse_cancel _ _ _ _ _ _ q621 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q623 := Oom.fuse_both _ _ _ _ _ _ q622 Oom.dotU (Int.ofNat 12) (Int.ofNat 0) (Int.ofNat 12) rfl
                                               have q626 := fun (q607 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False)
                                                 (q608 : Oom.Miss true q514 → Oom.Miss true q516 → Oom.Miss true q517 → Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU q200) → Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot
                                                 (Int.ofNat 1) (Oom.L 1) q200)) → Oom.Miss true q202 → Oom.Miss true q203 → Oom.Miss true q204 → False) (q609 : Oom.Miss true q514) (q610 : Oom.Miss true q516) (q611 : Oom.Miss true q517)
                                                 (q612 : Oom.Miss true q201) (q613 : Oom.Miss true q202) (q614 : Oom.Miss true q203) (q615 : Oom.Miss true q204) => have q617 := (fun (q616 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU
                                                 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q607 q616 :); have q619 := (Oom.weaken true true (Int.ofNat 11) (Int.ofNat 12) q200 rfl q612 :); have q625 := (fun (q618 : Oom.Holds false
                                                 (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => have q624 := (Oom.fuse_pos _ _ _ _ _ _ q623 rfl rfl rfl true _ q612 q618 :);
                                                 (q608 q609 q610 q611 q619 q624 q613 q614 q615 :) :); (Oom.pivot _ _ q617 q625 :)
                                               have q627 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                                               let q629 := Oom.L q13
                                               let q630 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q629 q196)
                                               let q632 := Oom.dot (Int.ofNat 1) q629 q515
                                               let q633 := Oom.dot (Int.ofNat 1) Oom.dotU q632
                                               let q634 := Oom.dot (Int.ofNat 1000) q101 Oom.dotZ
                                               let q635 := Oom.dot (Int.negSucc 9999) q193 q634
                                               let q636 := Oom.dot (Int.negSucc 9999) q193 (Oom.dot (Int.ofNat 1) q173 q634)
                                               let q637 := Oom.dot (Int.negSucc 9998) q193 (Oom.dot (Int.ofNat 1000) q101 q108)
                                               let q638 := Oom.dot (Int.negSucc 9998) q193 q634
                                               have q649 := Oom.fuse_right _ _ _ _ _ _ q74 q101 (Int.ofNat 3) (Int.ofNat 3) rfl
                                               have q650 := Oom.fuse_left _ _ _ _ _ _ q649 q193 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                               have q651 := Oom.fuse_left _ _ _ _ _ _ q650 q294 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q652 := Oom.fuse_left _ _ _ _ _ _ q651 q321 (Int.negSucc 103) (Int.negSucc 103) rfl
                                               have q653 := Oom.fuse_left _ _ _ _ _ _ q652 q510 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q654 := Oom.fuse_cancel _ _ _ _ _ _ q653 q629 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q655 := Oom.fuse_both _ _ _ _ _ _ q654 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
                                               have q657 := Oom.fuse_left _ _ _ _ _ _ q650 q321 (Int.negSucc 103) (Int.negSucc 103) rfl
                                               have q658 := Oom.fuse_left _ _ _ _ _ _ q657 q510 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q659 := Oom.fuse_cancel _ _ _ _ _ _ q658 q629 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q660 := Oom.fuse_both _ _ _ _ _ _ q659 Oom.dotU (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                               have q662 := Oom.fuse_both _ _ _ _ _ _ q74 q101 (Int.ofNat 1000) (Int.ofNat 3) (Int.ofNat 1003) rfl
                                               have q663 := Oom.fuse_left _ _ _ _ _ _ q662 q193 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                               have q664 := Oom.fuse_cancel _ _ _ _ _ _ q663 q629 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q665 := Oom.fuse_both _ _ _ _ _ _ q664 Oom.dotU (Int.ofNat 10) (Int.ofNat 1) (Int.ofNat 11) rfl
                                               have q667 := Oom.fuse_left _ _ _ _ _ _ q663 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q668 := Oom.fuse_cancel _ _ _ _ _ _ q667 q629 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q669 := Oom.fuse_both _ _ _ _ _ _ q668 Oom.dotU (Int.ofNat 11) (Int.ofNat 1) (Int.ofNat 12) (@Eq.refl ℤ (Int.ofNat 12))
                                               have q671 := Oom.fuse_left _ _ _ _ _ _ q662 q173 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q672 := Oom.fuse_left _ _ _ _ _ _ q671 q193 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                               have q673 := Oom.fuse_cancel _ _ _ _ _ _ q672 q629 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q674 := Oom.fuse_both _ _ _ _ _ _ q673 Oom.dotU (Int.ofNat 22) (Int.ofNat 1) (Int.ofNat 23) (@Eq.refl ℤ (Int.ofNat 23))
                                               have q676 := Oom.fuse_left _ _ _ _ _ _ q74 q80 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q677 := Oom.fuse_both _ _ _ _ _ _ q676 q101 (Int.ofNat 1000) (Int.ofNat 3) (Int.ofNat 1003) rfl
                                               have q678 := Oom.fuse_left _ _ _ _ _ _ q677 q193 (Int.negSucc 9998) (Int.negSucc 9998) rfl
                                               have q679 := Oom.fuse_cancel _ _ _ _ _ _ q678 q629 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q680 := Oom.fuse_both _ _ _ _ _ _ q679 Oom.dotU (Int.ofNat 27) (Int.ofNat 1) (Int.ofNat 28) rfl
                                               have q682 := Oom.fuse_left _ _ _ _ _ _ q662 q193 (Int.negSucc 9998) (Int.negSucc 9998) rfl
                                               have q683 := Oom.fuse_cancel _ _ _ _ _ _ q682 q629 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q684 := Oom.fuse_both _ _ _ _ _ _ q683 Oom.dotU (Int.ofNat 20) (Int.ofNat 1) (Int.ofNat 21) (@Eq.refl ℤ (Int.ofNat 21))
                                               have q688 := fun (q628 : Oom.Miss false q630 → False) (q631 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q629 (Oom.dot
                                                 (Int.negSucc 0) q510 (Oom.dot (Int.negSucc 103) q321 (Oom.dot (Int.negSucc 9999) q193 Oom.dotZ))))) → Oom.Miss true (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot
                                                 (Int.ofNat 1) q629 q635)) → Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.ofNat 1) q629 (Oom.dot (Int.ofNat 1) (Oom.L 1) q635))) → Oom.Miss true (Oom.dot
                                                 (Int.ofNat 22) Oom.dotU (Oom.dot (Int.ofNat 1) q629 q636)) → Oom.Miss true (Oom.dot (Int.ofNat 27) Oom.dotU (Oom.dot (Int.ofNat 1) q629 q637)) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU
                                                 (Oom.dot (Int.ofNat 1) q629 q638)) → False) (q639 : Oom.Miss true q514) (q640 : Oom.Miss true q516) (q641 : Oom.Miss true q517) (q642 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU q200))
                                                 (q643 : Oom.Miss true (Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) q200))) (q644 : Oom.Miss true q202) (q645 : Oom.Miss true q203) (q646 : Oom.Miss true q204) =>
                                                 have q686 := (fun (q648 : Oom.Holds false q630) => have q656 := (Oom.fuse_pos _ _ _ _ _ _ q655 rfl rfl rfl true _ q639 q648 :);
                                                 have q661 := (Oom.fuse_pos _ _ _ _ _ _ q660 rfl rfl rfl true _ q641 q648 :); have q666 := (Oom.fuse_pos _ _ _ _ _ _ q665 rfl rfl rfl true _ q642 q648 :);
                                                 have q670 := (Oom.fuse_pos _ _ _ _ _ _ q669 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q643 q648 :);
                                                 have q675 := (Oom.fuse_pos _ _ _ _ _ _ q674 rfl rfl rfl true _ q644 q648 :); have q681 := (Oom.fuse_pos _ _ _ _ _ _ q680 rfl rfl rfl true _ q645 q648 :);
                                                 have q685 := (Oom.fuse_pos _ _ _ _ _ _ q684 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q646 q648 :); (q631 q656 q640 q661 q666 q670 q675 q681 q685 :) :);
                                                 (Oom.pivot _ _ (fun (q647 : Oom.Miss false q630) => q628 q647) q686 :)
                                               have q689 := Oom.fuse_right _ _ _ _ _ _ q68 q101 (Int.ofNat 3) (Int.negSucc 2) rfl
                                               let q690 := Nat.card (q4.Site × q4.Site)
                                               let q691 := Oom.L (Nat.card (Fin q5) * q690)
                                               have q692 := Oom.fuse_left _ _ _ _ _ _ q689 q691 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q693 := Oom.fuse_cancel _ _ _ _ _ _ q692 q629 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q694 := Oom.fuse_both _ _ _ _ _ _ q693 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               let q696 := Oom.L q690
                                               let q697 := Oom.L (Nat.card (Fin q5))
                                               have q700 := fun (q695 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q691 (Oom.dot (Int.ofNat 1) q696 (Oom.dot (Int.ofNat 1) q697 Oom.dotZ)))))
                                                 (q698 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q691 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q690 _ rfl) (@Oom.Order.restore _ _ _ _
                                                 (@Oom.Order.ins _ q691 _ _ _ (@Oom.Order.step _ _ q697 q696 _ _ rfl) rfl) q695) q698
                                               have q701 := Oom.fuse_left _ _ _ _ _ _ q689 q697 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q702 := Oom.fuse_left _ _ _ _ _ _ q701 q696 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q703 := Oom.fuse_cancel _ _ _ _ _ _ q702 q691 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q704 := Oom.fuse_both _ _ _ _ _ _ q703 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q705 := Oom.fuse_both _ _ _ _ _ _ q74 q101 (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) rfl
                                               have q706 := Oom.fuse_left _ _ _ _ _ _ q705 q697 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q707 := Oom.fuse_cancel _ _ _ _ _ _ q706 q696 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q708 := Oom.fuse_both _ _ _ _ _ _ q707 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q709 := Oom.fuse_right _ _ _ _ _ _ q68 q101 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               let q710 := Oom.L q5
                                               have q711 := Oom.fuse_left _ _ _ _ _ _ q709 q710 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q712 := Oom.fuse_cancel _ _ _ _ _ _ q711 q697 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q713 := Oom.fuse_both _ _ _ _ _ _ q712 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q714 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q5))
                                               have q715 := Oom.Laws.L_leRow _ _ (@Base.P_m c.k c.M g.toBase)
                                               have q716 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
                                               have q717 := Oom.fuse_cancel _ _ _ _ _ _ q74 q101 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               let q718 := Oom.L (2 ^ c.R0)
                                               have q719 := Oom.fuse_cancel _ _ _ _ _ _ q717 q718 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q720 := Oom.fuse_both _ _ _ _ _ _ q719 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q721 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q718 (Oom.dot (Int.ofNat 1) q101 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R0)))
                                               have q722 := Oom.fuse_pos _ _ _ _ _ _ q720 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q721
                                               have q723 := Oom.fuse_left _ _ _ _ _ _ q709 q718 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               let q724 := Oom.L c.r0
                                               have q725 := Oom.fuse_cancel _ _ _ _ _ _ q723 q724 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q726 := Oom.fuse_both _ _ _ _ _ _ q725 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q727 := Oom.fuse_neg _ _ _ _ _ _ q726 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q722
                                               let q728 := Oom.dot (Int.ofNat 1) q718 Oom.dotZ
                                               have q729 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q724 q728))) _ q716 q727
                                               have q730 := Oom.fuse_cancel _ _ _ _ _ _ q717 q724 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q731 := Oom.fuse_both _ _ _ _ _ _ q730 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q732 := Oom.fuse_pos _ _ _ _ _ _ q731 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q729)
                                               have q733 := Oom.fuse_left _ _ _ _ _ _ q709 q724 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               let q734 := Oom.L g.P
                                               have q735 := Oom.fuse_cancel _ _ _ _ _ _ q733 q734 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q736 := Oom.fuse_both _ _ _ _ _ _ q735 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q737 := Oom.fuse_neg _ _ _ _ _ _ q736 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q732
                                               have q738 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q734 (Oom.dot (Int.ofNat 1) q724 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                 (@P_upper c g)) q737
                                               have q739 := Oom.fuse_cancel _ _ _ _ _ _ q717 q734 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q740 := Oom.fuse_both _ _ _ _ _ _ q739 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q741 := Oom.fuse_pos _ _ _ _ _ _ q740 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q738)
                                               have q742 := Oom.fuse_left _ _ _ _ _ _ q709 q734 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               let q743 := Oom.L q4.m
                                               have q744 := Oom.fuse_cancel _ _ _ _ _ _ q742 q743 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q745 := Oom.fuse_both _ _ _ _ _ _ q744 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q746 := Oom.fuse_neg _ _ _ _ _ _ q745 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q741
                                               have q747 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q743 (Oom.dot (Int.ofNat 1) q734 Oom.dotZ)))) _ q715 q746
                                               have q748 := Oom.fuse_cancel _ _ _ _ _ _ q717 q743 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q749 := Oom.fuse_both _ _ _ _ _ _ q748 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q750 := Oom.fuse_pos _ _ _ _ _ _ q749 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q747)
                                               have q751 := Oom.fuse_left _ _ _ _ _ _ q709 q743 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q752 := Oom.fuse_cancel _ _ _ _ _ _ q751 q710 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q753 := Oom.fuse_both _ _ _ _ _ _ q752 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q754 := Oom.fuse_neg _ _ _ _ _ _ q753 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q750
                                               have q755 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q67 q78)
                                               have q756 := Oom.fuse_pos _ _ _ _ _ _ q35 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q755
                                               have q757 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q161 q171)
                                               have q758 := Oom.fuse_pos _ _ _ _ _ _ q128 rfl rfl rfl true _ q756 q757
                                               have q759 := Oom.fuse_left _ _ _ _ _ _ q74 q101 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q760 := Oom.fuse_cancel _ _ _ _ _ _ q759 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q761 := Oom.fuse_both _ _ _ _ _ _ q760 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q762 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q627
                                               have q763 := Oom.fuse_pos _ _ _ _ _ _ q761 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q758 q762
                                               have q764 := Oom.fuse_left _ _ _ _ _ _ q709 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q765 := Oom.fuse_cancel _ _ _ _ _ _ q764 q710 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q766 := Oom.fuse_both _ _ _ _ _ _ q765 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q767 := Oom.fuse_neg _ _ _ _ _ _ q766 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q763
                                               have q768 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q710 (Oom.dot (Int.ofNat 1) q743 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q710 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q714 q754 q767
                                               have q769 := Oom.fuse_cancel _ _ _ _ _ _ q717 q710 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q770 := Oom.fuse_both _ _ _ _ _ _ q769 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                               have q771 := Oom.fuse_pos _ _ _ _ _ _ q770 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q768)
                                               have q772 := Oom.fuse_neg _ _ _ _ _ _ q713 rfl rfl rfl false false q771
                                               have q773 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q697 (Oom.dot (Int.ofNat 1) q710 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ q5
                                                 (@Oom.eq_le _ q5 (@Nat.card_fin q5))) q772
                                               have q774 := Oom.fuse_cancel _ _ _ _ _ _ q717 q697 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q775 := Oom.fuse_both _ _ _ _ _ _ q774 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                               have q776 := Oom.fuse_pos _ _ _ _ _ _ q775 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q773)
                                               have q777 := Oom.fuse_right _ _ _ _ _ _ q68 q101 (Int.ofNat 2) (Int.negSucc 1) rfl
                                               let q778 := Nat.card q4.Site
                                               let q779 := Oom.L (q778 * q778)
                                               have q780 := Oom.fuse_left _ _ _ _ _ _ q777 q779 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q781 := Oom.fuse_cancel _ _ _ _ _ _ q780 q696 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q782 := Oom.fuse_both _ _ _ _ _ _ q781 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q784 := Oom.L q778
                                               have q787 := fun (q783 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q779 (Oom.dot (Int.ofNat 2) q784 Oom.dotZ)))) (q785 : Oom.Miss false (Oom.dot
                                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q779 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q778 q778 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q779 _ _ _
                                                 (@Oom.Order.add _ _ _ q784 _ (@Eq.refl ℤ (Int.ofNat 2))) rfl) q783) q785
                                               have q788 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                                               have q789 := Oom.fuse_right _ _ _ _ _ _ q788 q101 (Int.ofNat 2) (Int.negSucc 0) rfl
                                               have q790 := Oom.fuse_left _ _ _ _ _ _ q789 q784 (Int.ofNat 2) (Int.ofNat 1) rfl
                                               have q791 := Oom.fuse_cancel _ _ _ _ _ _ q790 q779 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q792 := Oom.fuse_both _ _ _ _ _ _ q791 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q793 := Oom.Laws.L_leRow _ _ (@Base.P_site c.k c.M g.toBase)
                                               have q794 := Oom.fuse_cancel _ _ _ _ _ _ q742 q784 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q795 := Oom.fuse_both _ _ _ _ _ _ q794 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q796 := Oom.fuse_neg _ _ _ _ _ _ q795 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q741
                                               have q797 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q784 (Oom.dot (Int.ofNat 1) q734 Oom.dotZ)))) _ q793 q796
                                               have q798 := Oom.fuse_cancel _ _ _ _ _ _ q717 q784 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q799 := Oom.fuse_both _ _ _ _ _ _ q798 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q800 := Oom.fuse_pos _ _ _ _ _ _ q799 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q797)
                                               have q801 := Oom.fuse_neg _ _ _ _ _ _ q792 rfl rfl rfl false false q800
                                               have q802 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
                                               have q803 := Oom.fuse_right _ _ _ _ _ _ q802 q16 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999) rfl
                                               have q804 := Oom.fuse_cancel _ _ _ _ _ _ q803 q101 (Int.negSucc 1) (Int.ofNat 1) rfl
                                               have q805 := Oom.fuse_both _ _ _ _ _ _ q804 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q806 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000) (Int.ofNat 2000000000000000000000000000000000001)
                                               have q807 := Oom.fuse_cancel _ _ _ _ _ _ q806 q16 (Int.negSucc 1999999999999999999) (Int.ofNat 1) rfl
                                               have q808 := Oom.fuse_both _ _ _ _ _ _ q807 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q809 := Oom.fuse_pos _ _ _ _ _ _ q808 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q755
                                               have q810 := Oom.fuse_pos _ _ _ _ _ _ q805 rfl rfl rfl true _ q809 q757
                                               have q811 := Oom.fuse_cancel _ _ _ _ _ _ q777 q779 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q812 := Oom.fuse_both _ _ _ _ _ _ q811 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q813 := Oom.fuse_neg _ _ _ _ _ _ q812 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q810
                                               have q814 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q787 q801 q813)
                                               have q815 := Oom.fuse_cancel _ _ _ _ _ _ q74 q101 (Int.negSucc 1) (Int.ofNat 2) rfl
                                               have q816 := Oom.fuse_cancel _ _ _ _ _ _ q815 q779 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q817 := Oom.fuse_both _ _ _ _ _ _ q816 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q818 := Oom.fuse_pos _ _ _ _ _ _ q817 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q814
                                               have q819 := Oom.fuse_neg _ _ _ _ _ _ q782 rfl rfl rfl false false q818
                                               have q820 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q696 (Oom.dot (Int.ofNat 1) q779 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q690 _
                                                 (@Oom.eq_le q690 _ (@Nat.card_prod _ _))) q819
                                               have q821 := Oom.fuse_pos _ _ _ _ _ _ q708 rfl rfl rfl true _ q776 (Oom.FM.Forward.toHolds _ _ q820)
                                               have q822 := Oom.fuse_neg _ _ _ _ _ _ q704 rfl rfl rfl false false q821
                                               have q823 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 2)
                                               have q824 := Oom.fuse_right _ _ _ _ _ _ q823 q16 (Int.negSucc 999999999999999999) (Int.negSucc 1499999999999999999) rfl
                                               have q825 := Oom.fuse_cancel _ _ _ _ _ _ q824 q101 (Int.negSucc 2) (Int.ofNat 1) rfl
                                               have q826 := Oom.fuse_both _ _ _ _ _ _ q825 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1))
                                               have q827 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1500000000000000000) (Int.ofNat 1500000000000000000000000000000000001)
                                               have q828 := Oom.fuse_cancel _ _ _ _ _ _ q827 q16 (Int.negSucc 1499999999999999999) (Int.ofNat 1) rfl
                                               have q829 := Oom.fuse_both _ _ _ _ _ _ q828 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q830 := Oom.fuse_pos _ _ _ _ _ _ q829 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q755
                                               have q831 := Oom.fuse_pos _ _ _ _ _ _ q826 rfl rfl rfl true _ q830 q757
                                               have q832 := Oom.fuse_cancel _ _ _ _ _ _ q689 q691 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q833 := Oom.fuse_both _ _ _ _ _ _ q832 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
                                               have q834 := Oom.fuse_neg _ _ _ _ _ _ q833 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q831
                                               have q835 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q700 q822 q834)
                                               have q836 := Oom.fuse_cancel _ _ _ _ _ _ q74 q101 (Int.negSucc 2) (Int.ofNat 3) rfl
                                               have q837 := Oom.fuse_cancel _ _ _ _ _ _ q836 q691 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q838 := Oom.fuse_both _ _ _ _ _ _ q837 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                               have q839 := Oom.fuse_pos _ _ _ _ _ _ q838 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q835
                                               have q840 := Oom.fuse_neg _ _ _ _ _ _ q694 rfl rfl rfl false false q839
                                               have q841 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q629 (Oom.dot (Int.ofNat 1) q691 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q13 _
                                                 (@Oom.eq_le q13 _ (@Nat.card_prod _ _))) q840
                                               let q843 := Oom.L (Nat.card (Fin f.b))
                                               let q844 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q843 q324)
                                               let q846 := Oom.dot (Int.ofNat 1) q843 q632
                                               let q847 := Oom.dot (Int.ofNat 2) Oom.dotU q846
                                               let q848 := Oom.dot (Int.negSucc 0) q294 q635
                                               have q859 := Oom.fuse_cancel _ _ _ _ _ _ q533 q294 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q860 := Oom.fuse_left _ _ _ _ _ _ q859 q321 (Int.negSucc 103) (Int.negSucc 103) rfl
                                               have q861 := Oom.fuse_left _ _ _ _ _ _ q860 q510 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q862 := Oom.fuse_left _ _ _ _ _ _ q861 q629 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q863 := Oom.fuse_cancel _ _ _ _ _ _ q862 q843 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q864 := Oom.fuse_both _ _ _ _ _ _ q863 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                                               have q866 := Oom.fuse_left _ _ _ _ _ _ q74 q101 (Int.ofNat 1000) (Int.ofNat 1000) rfl
                                               have q867 := Oom.fuse_left _ _ _ _ _ _ q866 q193 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                               have q868 := Oom.fuse_cancel _ _ _ _ _ _ q867 q294 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q869 := Oom.fuse_left _ _ _ _ _ _ q868 q629 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q870 := Oom.fuse_cancel _ _ _ _ _ _ q869 q843 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q871 := Oom.fuse_both _ _ _ _ _ _ q870 Oom.dotU (Int.ofNat 10) (Int.ofNat 0) (Int.ofNat 10) rfl
                                               have q873 := Oom.fuse_left _ _ _ _ _ _ q868 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q874 := Oom.fuse_left _ _ _ _ _ _ q873 q629 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q875 := Oom.fuse_cancel _ _ _ _ _ _ q874 q843 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q876 := Oom.fuse_both _ _ _ _ _ _ q875 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) (@Eq.refl ℤ (Int.ofNat 11))
                                               have q878 := Oom.fuse_left _ _ _ _ _ _ q866 q173 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q879 := Oom.fuse_left _ _ _ _ _ _ q878 q193 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                               have q880 := Oom.fuse_cancel _ _ _ _ _ _ q879 q294 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q881 := Oom.fuse_left _ _ _ _ _ _ q880 q629 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q882 := Oom.fuse_cancel _ _ _ _ _ _ q881 q843 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q883 := Oom.fuse_both _ _ _ _ _ _ q882 Oom.dotU (Int.ofNat 22) (Int.ofNat 0) (Int.ofNat 22) rfl
                                               have q885 := Oom.fuse_left _ _ _ _ _ _ q676 q101 (Int.ofNat 1000) (Int.ofNat 1000) rfl
                                               have q886 := Oom.fuse_left _ _ _ _ _ _ q885 q193 (Int.negSucc 9998) (Int.negSucc 9998) rfl
                                               have q887 := Oom.fuse_cancel _ _ _ _ _ _ q886 q294 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q888 := Oom.fuse_left _ _ _ _ _ _ q887 q629 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q889 := Oom.fuse_cancel _ _ _ _ _ _ q888 q843 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q890 := Oom.fuse_both _ _ _ _ _ _ q889 Oom.dotU (Int.ofNat 27) (Int.ofNat 0) (Int.ofNat 27) rfl
                                               have q892 := Oom.fuse_left _ _ _ _ _ _ q866 q193 (Int.negSucc 9998) (Int.negSucc 9998) rfl
                                               have q893 := Oom.fuse_cancel _ _ _ _ _ _ q892 q294 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q894 := Oom.fuse_left _ _ _ _ _ _ q893 q629 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q895 := Oom.fuse_cancel _ _ _ _ _ _ q894 q843 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q896 := Oom.fuse_both _ _ _ _ _ _ q895 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) rfl
                                               have q900 := fun (q842 : Oom.Miss false q844 → False) (q845 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot
                                                 (Int.ofNat 1) q843 (Oom.dot (Int.ofNat 1) q629 q848))) → Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.ofNat 1) q843 (Oom.dot (Int.ofNat 1) q629 (Oom.dot (Int.ofNat 1)
                                                 (Oom.L 1) q848)))) → Oom.Miss true (Oom.dot (Int.ofNat 22) Oom.dotU (Oom.dot (Int.ofNat 1) q843 (Oom.dot (Int.ofNat 1) q629 (Oom.dot (Int.negSucc 0) q294 q636)))) → Oom.Miss true (Oom.dot
                                                 (Int.ofNat 27) Oom.dotU (Oom.dot (Int.ofNat 1) q843 (Oom.dot (Int.ofNat 1) q629 (Oom.dot (Int.negSucc 0) q294 q637)))) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot
                                                 (Int.ofNat 1) q843 (Oom.dot (Int.ofNat 1) q629 (Oom.dot (Int.negSucc 0) q294 q638)))) → False) (q849 : Oom.Miss true q633) (q850 : Oom.Miss true q516) (q851 : Oom.Miss true (Oom.dot
                                                 (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q629 (Oom.dot (Int.negSucc 0) q510 (Oom.dot (Int.negSucc 103) q321 (Oom.dot (Int.negSucc 9999) q193 Oom.dotZ)))))) (q852 : Oom.Miss true (Oom.dot
                                                 (Int.ofNat 10) Oom.dotU (Oom.dot (Int.ofNat 1) q629 q635))) (q853 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.ofNat 1) q629 (Oom.dot (Int.ofNat 1) (Oom.L 1) q635))))
                                                 (q854 : Oom.Miss true (Oom.dot (Int.ofNat 22) Oom.dotU (Oom.dot (Int.ofNat 1) q629 q636))) (q855 : Oom.Miss true (Oom.dot (Int.ofNat 27) Oom.dotU (Oom.dot (Int.ofNat 1) q629 q637)))
                                                 (q856 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.ofNat 1) q629 q638))) => have q898 := (fun (q858 : Oom.Holds false q844) =>
                                                 have q865 := (Oom.fuse_pos _ _ _ _ _ _ q864 rfl rfl rfl true _ q851 q858 :); have q872 := (Oom.fuse_pos _ _ _ _ _ _ q871 rfl rfl rfl true _ q852 q858 :);
                                                 have q877 := (Oom.fuse_pos _ _ _ _ _ _ q876 rfl rfl rfl true _ q853 q858 :); have q884 := (Oom.fuse_pos _ _ _ _ _ _ q883 rfl rfl rfl true _ q854 q858 :);
                                                 have q891 := (Oom.fuse_pos _ _ _ _ _ _ q890 rfl rfl rfl true _ q855 q858 :); have q897 := (Oom.fuse_pos _ _ _ _ _ _ q896 rfl rfl rfl true _ q856 q858 :);
                                                 (q845 q849 q850 q865 q872 q877 q884 q891 q897 :) :); (Oom.pivot _ _ (fun (q857 : Oom.Miss false q844) => q842 q857) q898 :)
                                               have q901 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin f.b))
                                               have q902 := Oom.fuse_right _ _ _ _ _ _ q68 q294 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               let q903 := Oom.L f.b
                                               have q904 := Oom.fuse_left _ _ _ _ _ _ q902 q903 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q905 := Oom.fuse_cancel _ _ _ _ _ _ q904 q843 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q906 := Oom.fuse_both _ _ _ _ _ _ q905 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q907 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.b_eq c f))
                                               have q908 := Oom.fuse_cancel _ _ _ _ _ _ q74 q294 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q909 := Oom.fuse_cancel _ _ _ _ _ _ q908 q459 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q910 := Oom.fuse_both _ _ _ _ _ _ q909 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q911 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q459 q324)) q475
                                               have q912 := Oom.fuse_pos _ _ _ _ _ _ q910 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q911
                                               have q913 := Oom.fuse_left _ _ _ _ _ _ q902 q459 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               let q914 := Oom.L (2 ^ f.d)
                                               have q915 := Oom.fuse_cancel _ _ _ _ _ _ q913 q914 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q916 := Oom.fuse_both _ _ _ _ _ _ q915 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q917 := Oom.fuse_neg _ _ _ _ _ _ q916 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q912
                                               have q918 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q914 (Oom.dot (Int.ofNat 1) q459 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ
                                                 (2 ^ f.d))) q917
                                               have q919 := Oom.fuse_cancel _ _ _ _ _ _ q908 q914 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q920 := Oom.fuse_both _ _ _ _ _ _ q919 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q921 := Oom.fuse_pos _ _ _ _ _ _ q920 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q918)
                                               have q922 := Oom.fuse_left _ _ _ _ _ _ q902 q914 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q923 := Oom.fuse_cancel _ _ _ _ _ _ q922 q903 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q924 := Oom.fuse_both _ _ _ _ _ _ q923 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q925 := Oom.fuse_neg _ _ _ _ _ _ q924 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q921
                                               have q926 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q903 (Oom.dot (Int.ofNat 1) q914 Oom.dotZ)))) _ q907 q925
                                               have q927 := Oom.fuse_cancel _ _ _ _ _ _ q908 q903 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q928 := Oom.fuse_both _ _ _ _ _ _ q927 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q929 := Oom.fuse_pos _ _ _ _ _ _ q928 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q926)
                                               have q930 := Oom.fuse_neg _ _ _ _ _ _ q906 rfl rfl rfl false false q929
                                               have q931 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q843 (Oom.dot (Int.ofNat 1) q903 Oom.dotZ)))) _ q901 q930
                                               let q933 := Oom.L q11
                                               let q934 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q933 (Oom.dot (Int.ofNat 1) q510 (Oom.dot (Int.ofNat 104) q321 q634)))
                                               let q936 := Oom.dot (Int.ofNat 1) q933 q846
                                               let q937 := Oom.dot (Int.ofNat 1) q933 (Oom.dot (Int.ofNat 1) q843 (Oom.dot (Int.ofNat 1) q629 (Oom.dot (Int.ofNat 1) (Oom.L 1) q515)))
                                               let q938 := Oom.dot (Int.ofNat 1) q173 Oom.dotZ
                                               let q939 := Oom.dot (Int.ofNat 1) q933 (Oom.dot (Int.ofNat 1) q843 (Oom.dot (Int.ofNat 1) q629 (Oom.dot (Int.negSucc 0) q510 (Oom.dot (Int.negSucc 103) q321 (Oom.dot (Int.negSucc 0) q294
                                                 (Oom.dot (Int.negSucc 9999) q193 q938))))))
                                               let q940 := Oom.dot (Int.ofNat 1) q933 (Oom.dot (Int.ofNat 1) q843 (Oom.dot (Int.ofNat 1) q629 (Oom.dot (Int.negSucc 0) q510 (Oom.dot (Int.negSucc 103) q321 (Oom.dot (Int.negSucc 0) q294
                                                 (Oom.dot (Int.negSucc 9998) q193 q108))))))
                                               let q941 := Oom.dot (Int.ofNat 1) q933 (Oom.dot (Int.ofNat 1) q843 (Oom.dot (Int.ofNat 1) q629 (Oom.dot (Int.negSucc 0) q510 (Oom.dot (Int.negSucc 103) q321 (Oom.dot (Int.negSucc 0) q294
                                                 (Oom.dot (Int.negSucc 9998) q193 Oom.dotZ))))))
                                               have q952 := Oom.fuse_right _ _ _ _ _ _ q74 q101 (Int.ofNat 1000) (Int.ofNat 1000) rfl
                                               have q953 := Oom.fuse_left _ _ _ _ _ _ q952 q193 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                               have q954 := Oom.fuse_left _ _ _ _ _ _ q953 q294 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q955 := Oom.fuse_cancel _ _ _ _ _ _ q954 q321 (Int.negSucc 103) (Int.ofNat 104) rfl
                                               have q956 := Oom.fuse_cancel _ _ _ _ _ _ q955 q510 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q957 := Oom.fuse_left _ _ _ _ _ _ q956 q629 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q958 := Oom.fuse_left _ _ _ _ _ _ q957 q843 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q959 := Oom.fuse_cancel _ _ _ _ _ _ q958 q933 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q960 := Oom.fuse_both _ _ _ _ _ _ q959 Oom.dotU (Int.ofNat 10) (Int.ofNat 0) (Int.ofNat 10) rfl
                                               have q962 := Oom.fuse_left _ _ _ _ _ _ q956 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q963 := Oom.fuse_left _ _ _ _ _ _ q962 q629 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q964 := Oom.fuse_left _ _ _ _ _ _ q963 q843 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q965 := Oom.fuse_cancel _ _ _ _ _ _ q964 q933 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q966 := Oom.fuse_both _ _ _ _ _ _ q965 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) rfl
                                               have q968 := Oom.fuse_left _ _ _ _ _ _ q952 q173 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q969 := Oom.fuse_left _ _ _ _ _ _ q968 q193 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                               have q970 := Oom.fuse_left _ _ _ _ _ _ q969 q294 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q971 := Oom.fuse_cancel _ _ _ _ _ _ q970 q321 (Int.negSucc 103) (Int.ofNat 104) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q972 := Oom.fuse_cancel _ _ _ _ _ _ q971 q510 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q973 := Oom.fuse_left _ _ _ _ _ _ q972 q629 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q974 := Oom.fuse_left _ _ _ _ _ _ q973 q843 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q975 := Oom.fuse_cancel _ _ _ _ _ _ q974 q933 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q976 := Oom.fuse_both _ _ _ _ _ _ q975 Oom.dotU (Int.ofNat 22) (Int.ofNat 0) (Int.ofNat 22) rfl
                                               have q978 := Oom.fuse_right _ _ _ _ _ _ q676 q101 (Int.ofNat 1000) (Int.ofNat 1000) rfl
                                               have q979 := Oom.fuse_left _ _ _ _ _ _ q978 q193 (Int.negSucc 9998) (Int.negSucc 9998) rfl
                                               have q980 := Oom.fuse_left _ _ _ _ _ _ q979 q294 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q981 := Oom.fuse_cancel _ _ _ _ _ _ q980 q321 (Int.negSucc 103) (Int.ofNat 104) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q982 := Oom.fuse_cancel _ _ _ _ _ _ q981 q510 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q983 := Oom.fuse_left _ _ _ _ _ _ q982 q629 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q984 := Oom.fuse_left _ _ _ _ _ _ q983 q843 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q985 := Oom.fuse_cancel _ _ _ _ _ _ q984 q933 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q986 := Oom.fuse_both _ _ _ _ _ _ q985 Oom.dotU (Int.ofNat 27) (Int.ofNat 0) (Int.ofNat 27) rfl
                                               have q988 := Oom.fuse_left _ _ _ _ _ _ q952 q193 (Int.negSucc 9998) (Int.negSucc 9998) rfl
                                               have q989 := Oom.fuse_left _ _ _ _ _ _ q988 q294 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q990 := Oom.fuse_cancel _ _ _ _ _ _ q989 q321 (Int.negSucc 103) (Int.ofNat 104) rfl
                                               have q991 := Oom.fuse_cancel _ _ _ _ _ _ q990 q510 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q992 := Oom.fuse_left _ _ _ _ _ _ q991 q629 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q993 := Oom.fuse_left _ _ _ _ _ _ q992 q843 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q994 := Oom.fuse_cancel _ _ _ _ _ _ q993 q933 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q995 := Oom.fuse_both _ _ _ _ _ _ q994 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) rfl
                                               have q999 := fun (q932 : Oom.Miss false q934 → False) (q935 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true (Oom.dot (Int.ofNat 10) Oom.dotU q936) → Oom.Miss true
                                                 (Oom.dot (Int.ofNat 11) Oom.dotU q937) → Oom.Miss true (Oom.dot (Int.ofNat 22) Oom.dotU q939) → Oom.Miss true (Oom.dot (Int.ofNat 27) Oom.dotU q940) → Oom.Miss true (Oom.dot
                                                 (Int.ofNat 20) Oom.dotU q941) → False) (q942 : Oom.Miss true q633) (q943 : Oom.Miss true q516) (q944 : Oom.Miss true q847) (q945 : Oom.Miss true (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot
                                                 (Int.ofNat 1) q843 (Oom.dot (Int.ofNat 1) q629 q848)))) (q946 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.ofNat 1) q843 (Oom.dot (Int.ofNat 1) q629 (Oom.dot (Int.ofNat 1)
                                                 (Oom.L 1) q848))))) (q947 : Oom.Miss true (Oom.dot (Int.ofNat 22) Oom.dotU (Oom.dot (Int.ofNat 1) q843 (Oom.dot (Int.ofNat 1) q629 (Oom.dot (Int.negSucc 0) q294 q636)))))
                                                 (q948 : Oom.Miss true (Oom.dot (Int.ofNat 27) Oom.dotU (Oom.dot (Int.ofNat 1) q843 (Oom.dot (Int.ofNat 1) q629 (Oom.dot (Int.negSucc 0) q294 q637))))) (q949 : Oom.Miss true (Oom.dot
                                                 (Int.ofNat 20) Oom.dotU (Oom.dot (Int.ofNat 1) q843 (Oom.dot (Int.ofNat 1) q629 (Oom.dot (Int.negSucc 0) q294 q638))))) => have q997 := (fun (q951 : Oom.Holds false q934) =>
                                                 have q961 := (Oom.fuse_pos _ _ _ _ _ _ q960 rfl rfl rfl true _ q945 q951 :); have q967 := (Oom.fuse_pos _ _ _ _ _ _ q966 rfl rfl rfl true _ q946 q951 :);
                                                 have q977 := (Oom.fuse_pos _ _ _ _ _ _ q976 rfl rfl rfl true _ q947 q951 :); have q987 := (Oom.fuse_pos _ _ _ _ _ _ q986 rfl rfl rfl true _ q948 q951 :);
                                                 have q996 := (Oom.fuse_pos _ _ _ _ _ _ q995 rfl rfl rfl true _ q949 q951 :); (q935 q942 q943 q944 q961 q967 q977 q987 q996 :) :);
                                                 (Oom.pivot _ _ (fun (q950 : Oom.Miss false q934) => q932 q950) q997 :)
                                               have q1000 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin (spool f)))
                                               have q1001 := Oom.fuse_right _ _ _ _ _ _ q68 q101 (Int.ofNat 1000) (Int.negSucc 999) rfl
                                               have q1002 := Oom.fuse_right _ _ _ _ _ _ q1001 q321 (Int.ofNat 104) (Int.negSucc 103) rfl
                                               have q1003 := Oom.fuse_right _ _ _ _ _ _ q1002 q510 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1004 := Oom.fuse_left _ _ _ _ _ _ q1003 (Oom.L (spool f)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q1005 := Oom.fuse_cancel _ _ _ _ _ _ q1004 q933 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1006 := Oom.fuse_both _ _ _ _ _ _ q1005 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q1007 := Oom.fuse_cancel _ _ _ _ _ _ q74 q101 (Int.negSucc 999) (Int.ofNat 1000) rfl
                                               have q1008 := Oom.fuse_cancel _ _ _ _ _ _ q1007 q321 (Int.negSucc 103) (Int.ofNat 104) rfl
                                               have q1009 := Oom.fuse_cancel _ _ _ _ _ _ q1008 q510 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1010 := Oom.fuse_cancel _ _ _ _ _ _ q1009 (Oom.L (spool f)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1011 := Oom.fuse_both _ _ _ _ _ _ q1010 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               let q1013 := c.r0 ^ shield 1000
                                               let q1014 := f.w * q1013
                                               let q1015 := Oom.L q1014
                                               let q1016 := Oom.L q1013
                                               let q1017 := Oom.L f.w
                                               have q1020 := fun (q1012 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1015 (Oom.dot (Int.ofNat 1) q1016 (Oom.dot (Int.ofNat 1) q1017 Oom.dotZ)))))
                                                 (q1018 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1015 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1014)) (@Oom.Order.restore _ _ _ _
                                                 (@Oom.Order.ins _ q1015 _ _ _ (@Oom.Order.step _ _ q1017 q1016 _ _ rfl) rfl) q1012) q1018
                                               have q1021 := Oom.fuse_left _ _ _ _ _ _ q1003 q1017 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1022 := Oom.fuse_left _ _ _ _ _ _ q1021 q1016 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q1023 := Oom.fuse_cancel _ _ _ _ _ _ q1022 q1015 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1024 := Oom.fuse_both _ _ _ _ _ _ q1023 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1025 := Oom.fuse_left _ _ _ _ _ _ q1007 q321 (Int.negSucc 103) (Int.negSucc 103) rfl
                                               have q1026 := Oom.fuse_left _ _ _ _ _ _ q1025 q510 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1027 := Oom.fuse_left _ _ _ _ _ _ q1026 q1017 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q1028 := Oom.fuse_cancel _ _ _ _ _ _ q1027 q1016 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1029 := Oom.fuse_both _ _ _ _ _ _ q1028 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q1030 := Oom.fuse_cancel _ _ _ _ _ _ q74 q321 (Int.negSucc 103) (Int.ofNat 104) rfl
                                               have q1031 := Oom.fuse_cancel _ _ _ _ _ _ q1030 q510 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1032 := Oom.fuse_cancel _ _ _ _ _ _ q1031 q1017 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1033 := Oom.fuse_both _ _ _ _ _ _ q1032 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1034 := Oom.fuse_right _ _ _ _ _ _ q68 q321 (Int.ofNat 104) (Int.negSucc 103) rfl
                                               have q1035 := Oom.fuse_right _ _ _ _ _ _ q1034 q510 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               let q1036 := c.s ^ shield 104
                                               let q1037 := f.d * q1036
                                               let q1038 := Oom.L q1037
                                               have q1039 := Oom.fuse_left _ _ _ _ _ _ q1035 q1038 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1040 := Oom.fuse_cancel _ _ _ _ _ _ q1039 q1017 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1041 := Oom.fuse_both _ _ _ _ _ _ q1040 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               let q1043 := Oom.L q1036
                                               let q1045 := Oom.dot (Int.negSucc 0) q1038 Oom.dotZ
                                               have q1047 := fun (q1042 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1038 (Oom.dot (Int.ofNat 1) q1043 (Oom.dot (Int.ofNat 1) q576 Oom.dotZ)))))
                                                 (q1044 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1045)) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1037)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1038 _ _ _
                                                 (@Oom.Order.step _ _ q576 q1043 _ _ rfl) rfl) q1042) q1044
                                               have q1048 := Oom.fuse_left _ _ _ _ _ _ q1035 q576 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1049 := Oom.fuse_left _ _ _ _ _ _ q1048 q1043 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q1050 := Oom.fuse_cancel _ _ _ _ _ _ q1049 q1038 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1051 := Oom.fuse_both _ _ _ _ _ _ q1050 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1052 := Oom.fuse_left _ _ _ _ _ _ q1030 q510 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1053 := Oom.fuse_left _ _ _ _ _ _ q1052 q576 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1054 := Oom.fuse_cancel _ _ _ _ _ _ q1053 q1043 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1055 := Oom.fuse_both _ _ _ _ _ _ q1054 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1056 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q1036) _ (shield_eq 104) (@Eq.refl Bool true)
                                               have q1057 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 104)
                                               have q1058 := Oom.fuse_right _ _ _ _ _ _ q1057 q321 (Int.ofNat 104) (Int.negSucc 0) rfl
                                               have q1059 := Oom.fuse_left _ _ _ _ _ _ q1058 q547 (Int.ofNat 104) (Int.ofNat 1) rfl
                                               have q1060 := Oom.fuse_cancel _ _ _ _ _ _ q1059 q1043 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1061 := Oom.fuse_both _ _ _ _ _ _ q1060 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q1062 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                                               have q1063 := Oom.fuse_right _ _ _ _ _ _ q68 q321 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1064 := Oom.fuse_left _ _ _ _ _ _ q1063 q562 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1065 := Oom.fuse_cancel _ _ _ _ _ _ q1064 q547 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1066 := Oom.fuse_both _ _ _ _ _ _ q1065 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1067 := Oom.fuse_cancel _ _ _ _ _ _ q74 q321 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1068 := Oom.fuse_cancel _ _ _ _ _ _ q1067 q562 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1069 := Oom.fuse_both _ _ _ _ _ _ q1068 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q1070 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q562 (Oom.dot (Int.ofNat 1) q321 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S)))
                                               have q1071 := Oom.fuse_pos _ _ _ _ _ _ q1069 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1070
                                               have q1072 := Oom.fuse_neg _ _ _ _ _ _ q1066 rfl rfl rfl false false q1071
                                               have q1073 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q547 (Oom.dot (Int.ofNat 1) q562 Oom.dotZ)))) _ q1062 q1072
                                               have q1074 := Oom.fuse_cancel _ _ _ _ _ _ q1067 q547 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1075 := Oom.fuse_both _ _ _ _ _ _ q1074 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q1076 := Oom.fuse_pos _ _ _ _ _ _ q1075 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1073)
                                               have q1077 := Oom.fuse_neg _ _ _ _ _ _ q1061 rfl rfl rfl false false q1076
                                               have q1078 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104) (Int.ofNat 1)
                                               have q1079 := Oom.fuse_right _ _ _ _ _ _ q1078 q193 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999) rfl
                                               have q1080 := Oom.fuse_cancel _ _ _ _ _ _ q1079 q321 (Int.negSucc 103) (Int.ofNat 1) rfl
                                               have q1081 := Oom.fuse_both _ _ _ _ _ _ q1080 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q1082 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000) (Int.ofNat 1)
                                               have q1083 := Oom.fuse_right _ _ _ _ _ _ q1082 q101 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
                                               have q1084 := Oom.fuse_cancel _ _ _ _ _ _ q1083 q193 (Int.negSucc 103999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1085 := Oom.fuse_both _ _ _ _ _ _ q1084 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q1086 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                               have q1087 := @Eq.refl ℤ (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999)
                                               have q1088 := Oom.fuse_right _ _ _ _ _ _ q1086 q16 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) q1087
                                               have q1089 := Oom.fuse_cancel _ _ _ _ _ _ q1088 q101 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1090 := Oom.fuse_both _ _ _ _ _ _ q1089 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q1091 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000)
                                                 (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                               have q1092 := Oom.fuse_cancel _ _ _ _ _ _ q1091 q16 (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1093 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                               have q1094 := Oom.fuse_both _ _ _ _ _ _ q1092 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1093
                                               have q1095 := Oom.fuse_pos _ _ _ _ _ _ q1094 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q755
                                               have q1096 := Oom.fuse_pos _ _ _ _ _ _ q1090 rfl rfl rfl true _ q1095 q757
                                               have q1097 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q257 q291)
                                               have q1098 := Oom.fuse_pos _ _ _ _ _ _ q1085 rfl rfl rfl true _ q1096 q1097
                                               have q1099 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q341 q351)
                                               have q1100 := Oom.fuse_pos _ _ _ _ _ _ q1081 rfl rfl rfl true _ q1098 q1099
                                               have q1101 := Oom.fuse_cancel _ _ _ _ _ _ q1034 q1043 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1102 := Oom.fuse_both _ _ _ _ _ _ q1101 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q1103 := Oom.fuse_neg _ _ _ _ _ _ q1102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1100
                                               let q1104 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1043 Oom.dotZ)
                                               have q1105 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1043 (Oom.dot (Int.ofNat 104) q547 Oom.dotZ))))
                                                 (Oom.Miss false q1104) _ q1056 q1077 q1103
                                               have q1106 := Oom.fuse_pos _ _ _ _ _ _ q1055 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q599 q576 _ _ (@Eq.refl ℤ
                                                 (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ q605))
                                                 (Oom.FM.Forward.toHolds _ _ q1105)
                                               have q1107 := Oom.fuse_neg _ _ _ _ _ _ q1051 rfl rfl rfl false false q1106
                                               have q1108 := Oom.fuse_left _ _ _ _ _ _ q74 q321 (Int.negSucc 103) (Int.negSucc 103) rfl
                                               have q1109 := Oom.fuse_cancel _ _ _ _ _ _ q1108 q510 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1110 := Oom.fuse_both _ _ _ _ _ _ q1109 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q1111 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor f.bits)
                                               have q1112 := Oom.fuse_pos _ _ _ _ _ _ q1110 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1100 q1111
                                               have q1113 := Oom.fuse_cancel _ _ _ _ _ _ q1035 q1038 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1114 := Oom.fuse_both _ _ _ _ _ _ q1113 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q1115 := Oom.fuse_neg _ _ _ _ _ _ q1114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1112
                                               have q1116 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1047 q1107 q1115)
                                               have q1117 := Oom.fuse_cancel _ _ _ _ _ _ q1031 q1038 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1118 := Oom.fuse_both _ _ _ _ _ _ q1117 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1119 := Oom.fuse_pos _ _ _ _ _ _ q1118 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1116
                                               have q1120 := Oom.fuse_neg _ _ _ _ _ _ q1041 rfl rfl rfl false false q1119
                                               have q1121 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1017 (Oom.dot (Int.ofNat 1) q1038 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                 (@Oom.eq_le _ _ (@Focus.w_eq c f))) q1120
                                               have q1122 := Oom.fuse_pos _ _ _ _ _ _ q1033 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1121)
                                               have q1123 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q1013) _ (shield_eq 1000) (@Eq.refl Bool true)
                                               have q1124 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000)
                                               have q1125 := Oom.fuse_right _ _ _ _ _ _ q1124 q101 (Int.ofNat 1000) (Int.negSucc 0) rfl
                                               have q1126 := Oom.fuse_left _ _ _ _ _ _ q1125 q724 (Int.ofNat 1000) (Int.ofNat 1) rfl
                                               have q1127 := Oom.fuse_cancel _ _ _ _ _ _ q1126 q1016 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1128 := Oom.fuse_both _ _ _ _ _ _ q1127 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q1129 := Oom.fuse_neg _ _ _ _ _ _ q1128 rfl rfl rfl false false q732
                                               have q1130 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000) (Int.ofNat 1)
                                               have q1131 := Oom.fuse_right _ _ _ _ _ _ q1130 q16 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999) rfl
                                               have q1132 := Oom.fuse_cancel _ _ _ _ _ _ q1131 q101 (Int.negSucc 999) (Int.ofNat 1) rfl
                                               have q1133 := Oom.fuse_both _ _ _ _ _ _ q1132 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q1134 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000) (Int.ofNat 1000000000000000000000000000000000000001)
                                               have q1135 := Oom.fuse_cancel _ _ _ _ _ _ q1134 q16 (Int.negSucc 999999999999999999999) (Int.ofNat 1) rfl
                                               have q1136 := Oom.fuse_both _ _ _ _ _ _ q1135 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                               have q1137 := Oom.fuse_pos _ _ _ _ _ _ q1136 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q755
                                               have q1138 := Oom.fuse_pos _ _ _ _ _ _ q1133 rfl rfl rfl true _ q1137 q757
                                               have q1139 := Oom.fuse_cancel _ _ _ _ _ _ q1001 q1016 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1140 := Oom.fuse_both _ _ _ _ _ _ q1139 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q1141 := Oom.fuse_neg _ _ _ _ _ _ q1140 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1138
                                               have q1142 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1016 (Oom.dot (Int.ofNat 1000) q724 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1016 Oom.dotZ))) _ q1123 q1129 q1141
                                               have q1143 := Oom.fuse_pos _ _ _ _ _ _ q1029 rfl rfl rfl true _ q1122 (Oom.FM.Forward.toHolds _ _ q1142)
                                               have q1144 := Oom.fuse_neg _ _ _ _ _ _ q1024 rfl rfl rfl false false q1143
                                               have q1145 := Oom.fuse_left _ _ _ _ _ _ q74 q101 (Int.negSucc 999) (Int.negSucc 999) rfl
                                               have q1146 := Oom.fuse_left _ _ _ _ _ _ q1145 q321 (Int.negSucc 103) (Int.negSucc 103) rfl
                                               have q1147 := Oom.fuse_cancel _ _ _ _ _ _ q1146 q510 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1148 := Oom.fuse_both _ _ _ _ _ _ q1147 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q1149 := Oom.fuse_left _ _ _ _ _ _ q1078 q101 (Int.negSucc 999) (Int.negSucc 999) rfl
                                               have q1150 := Oom.fuse_right _ _ _ _ _ _ q1149 q193 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999) rfl
                                               have q1151 := Oom.fuse_cancel _ _ _ _ _ _ q1150 q321 (Int.negSucc 103) (Int.ofNat 1) rfl
                                               have q1152 := Oom.fuse_both _ _ _ _ _ _ q1151 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q1153 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001000) (Int.ofNat 1)
                                               have q1154 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000999999999999999999999)
                                               have q1155 := Oom.fuse_right _ _ _ _ _ _ q1153 q16 (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000000999999999999999999999) q1154
                                               have q1156 := Oom.fuse_cancel _ _ _ _ _ _ q1155 q101 (Int.negSucc 104000000000000000000000000000000000000000000000000000999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1157 := Oom.fuse_both _ _ _ _ _ _ q1156 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q1158 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001000000000000000000000)
                                                 (Int.ofNat 104000000000000000000000000000000000000000000000000001000000000000000000000000000000000000001)
                                               have q1159 := Oom.fuse_cancel _ _ _ _ _ _ q1158 q16 (Int.negSucc 104000000000000000000000000000000000000000000000000000999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1160 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000)
                                               have q1161 := Oom.fuse_both _ _ _ _ _ _ q1159 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1160
                                               have q1162 := Oom.fuse_pos _ _ _ _ _ _ q1161 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q755
                                               have q1163 := Oom.fuse_pos _ _ _ _ _ _ q1157 rfl rfl rfl true _ q1162 q757
                                               have q1164 := Oom.fuse_both _ _ _ _ _ _ q1082 q101 (Int.negSucc 999) (Int.negSucc 999999999999999999999999999999999999)
                                                 (Int.negSucc 104000000000000000000000000000000000000000000000000000999) rfl
                                               have q1165 := Oom.fuse_cancel _ _ _ _ _ _ q1164 q193 (Int.negSucc 103999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1166 := Oom.fuse_both _ _ _ _ _ _ q1165 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q1167 := Oom.fuse_pos _ _ _ _ _ _ q1166 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1163 q1097
                                               have q1168 := Oom.fuse_pos _ _ _ _ _ _ q1152 rfl rfl rfl true _ q1167 q1099
                                               have q1169 := Oom.fuse_pos _ _ _ _ _ _ q1148 rfl rfl rfl true _ q1168 q1111
                                               have q1170 := Oom.fuse_cancel _ _ _ _ _ _ q1003 q1015 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1171 := Oom.fuse_both _ _ _ _ _ _ q1170 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q1172 := Oom.fuse_neg _ _ _ _ _ _ q1171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1169
                                               have q1173 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1020 q1144 q1172)
                                               have q1174 := Oom.fuse_cancel _ _ _ _ _ _ q1009 q1015 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1175 := Oom.fuse_both _ _ _ _ _ _ q1174 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1176 := Oom.fuse_pos _ _ _ _ _ _ q1175 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1173
                                               have q1177 := Oom.fuse_left _ _ _ _ _ _ q1003 q1015 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1178 := Oom.fuse_cancel _ _ _ _ _ _ q1177 (Oom.L (spool f)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1179 := Oom.fuse_both _ _ _ _ _ _ q1178 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1180 := Oom.fuse_neg _ _ _ _ _ _ q1179 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1176
                                               have q1181 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (spool f)) (Oom.dot (Int.ofNat 1) q1015 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                 (@Oom.eq_le _ _ rfl)) q1180
                                               have q1182 := Oom.fuse_pos _ _ _ _ _ _ q1011 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1181)
                                               have q1183 := Oom.fuse_neg _ _ _ _ _ _ q1006 rfl rfl rfl false false q1182
                                               have q1184 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q933 (Oom.dot (Int.ofNat 1) (Oom.L (spool f)) Oom.dotZ)))) _ q1000 q1183
                                               let q1187 := Oom.dot (Int.ofNat 6) Oom.dotU q936
                                               let q1188 := Oom.dot (Int.ofNat 4) Oom.dotU q937
                                               let q1189 := Oom.dot (Int.ofNat 1) (Oom.L 16) q937
                                               let q1190 := Oom.dot (Int.ofNat 7) Oom.dotU q1189
                                               let q1191 := Oom.dot (Int.ofNat 1) (Oom.L 16) q936
                                               let q1192 := Oom.dot (Int.ofNat 6) Oom.dotU q1191
                                               let q1193 := Oom.dot (Int.ofNat 18) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q939)
                                               let q1194 := Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q941)
                                               have q1208 := Oom.fuse_left _ _ _ _ _ _ q534 q321 (Int.negSucc 103) (Int.negSucc 103) rfl
                                               have q1209 := Oom.fuse_left _ _ _ _ _ _ q1208 q510 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1210 := Oom.fuse_left _ _ _ _ _ _ q1209 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q1211 := Oom.fuse_left _ _ _ _ _ _ q1210 q629 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1212 := Oom.fuse_left _ _ _ _ _ _ q1211 q843 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1213 := Oom.fuse_left _ _ _ _ _ _ q1212 q933 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1214 := Oom.fuse_cancel _ _ _ _ _ _ q1213 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1215 := Oom.fuse_both _ _ _ _ _ _ q1214 Oom.dotU (Int.ofNat 7) (Int.ofNat 4) (Int.ofNat 11) rfl
                                               have q1217 := Oom.fuse_left _ _ _ _ _ _ q1209 q629 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1218 := Oom.fuse_left _ _ _ _ _ _ q1217 q843 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1219 := Oom.fuse_left _ _ _ _ _ _ q1218 q933 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1220 := Oom.fuse_cancel _ _ _ _ _ _ q1219 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1221 := Oom.fuse_both _ _ _ _ _ _ q1220 Oom.dotU (Int.ofNat 6) (Int.ofNat 4) (Int.ofNat 10) rfl
                                               have q1223 := Oom.fuse_left _ _ _ _ _ _ q74 q173 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1224 := Oom.fuse_left _ _ _ _ _ _ q1223 q193 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                               have q1225 := Oom.fuse_left _ _ _ _ _ _ q1224 q294 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1226 := Oom.fuse_left _ _ _ _ _ _ q1225 q321 (Int.negSucc 103) (Int.negSucc 103) (@Eq.refl ℤ (Int.negSucc 103))
                                               have q1227 := Oom.fuse_left _ _ _ _ _ _ q1226 q510 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1228 := Oom.fuse_left _ _ _ _ _ _ q1227 q629 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1229 := Oom.fuse_left _ _ _ _ _ _ q1228 q843 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1230 := Oom.fuse_left _ _ _ _ _ _ q1229 q933 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1231 := Oom.fuse_cancel _ _ _ _ _ _ q1230 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1232 := Oom.fuse_both _ _ _ _ _ _ q1231 Oom.dotU (Int.ofNat 18) (Int.ofNat 4) (Int.ofNat 22) rfl
                                               have q1234 := Oom.fuse_left _ _ _ _ _ _ q676 q193 (Int.negSucc 9998) (Int.negSucc 9998) rfl
                                               have q1235 := Oom.fuse_left _ _ _ _ _ _ q1234 q294 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1236 := Oom.fuse_left _ _ _ _ _ _ q1235 q321 (Int.negSucc 103) (Int.negSucc 103) (@Eq.refl ℤ (Int.negSucc 103))
                                               have q1237 := Oom.fuse_left _ _ _ _ _ _ q1236 q510 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q1238 := Oom.fuse_left _ _ _ _ _ _ q1237 q629 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1239 := Oom.fuse_left _ _ _ _ _ _ q1238 q843 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1240 := Oom.fuse_left _ _ _ _ _ _ q1239 q933 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1241 := Oom.fuse_cancel _ _ _ _ _ _ q1240 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1242 := Oom.fuse_both _ _ _ _ _ _ q1241 Oom.dotU (Int.ofNat 23) (Int.ofNat 4) (Int.ofNat 27) rfl
                                               have q1244 := Oom.fuse_left _ _ _ _ _ _ q74 q193 (Int.negSucc 9998) (Int.negSucc 9998) rfl
                                               have q1245 := Oom.fuse_left _ _ _ _ _ _ q1244 q294 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1246 := Oom.fuse_left _ _ _ _ _ _ q1245 q321 (Int.negSucc 103) (Int.negSucc 103) rfl
                                               have q1247 := Oom.fuse_left _ _ _ _ _ _ q1246 q510 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q1248 := Oom.fuse_left _ _ _ _ _ _ q1247 q629 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1249 := Oom.fuse_left _ _ _ _ _ _ q1248 q843 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1250 := Oom.fuse_left _ _ _ _ _ _ q1249 q933 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1251 := Oom.fuse_cancel _ _ _ _ _ _ q1250 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1252 := Oom.fuse_both _ _ _ _ _ _ q1251 Oom.dotU (Int.ofNat 16) (Int.ofNat 4) (Int.ofNat 20) rfl
                                               have q1256 := fun (q1185 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ)) → False)
                                                 (q1186 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true q1187 → Oom.Miss true q1188 → Oom.Miss true q1190 → Oom.Miss true q1192 → Oom.Miss true q1193 → Oom.Miss true
                                                 (Oom.dot (Int.ofNat 23) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q940)) → Oom.Miss true q1194 → False) (q1195 : Oom.Miss true q633) (q1196 : Oom.Miss true q516) (q1197 : Oom.Miss true q847)
                                                 (q1198 : Oom.Miss true (Oom.dot (Int.ofNat 10) Oom.dotU q936)) (q1199 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU q937)) (q1200 : Oom.Miss true (Oom.dot (Int.ofNat 22) Oom.dotU q939))
                                                 (q1201 : Oom.Miss true (Oom.dot (Int.ofNat 27) Oom.dotU q940)) (q1202 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU q941)) => have q1204 := (fun (q1203 : Oom.Miss false (Oom.dot
                                                 (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) => q1185 q1203 :); have q1206 := (Oom.weaken true true (Int.ofNat 6) (Int.ofNat 10) q936 rfl q1198 :);
                                                 have q1207 := (Oom.weaken true true (Int.ofNat 4) (Int.ofNat 11) q937 rfl q1199 :); have q1255 := (fun (q1205 : Oom.Holds false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0)
                                                 (Oom.L 16) Oom.dotZ))) => have q1216 := (Oom.fuse_pos _ _ _ _ _ _ q1215 rfl rfl rfl true _ q1199 q1205 :); have q1222 := (Oom.fuse_pos _ _ _ _ _ _ q1221 rfl rfl rfl true _ q1198 q1205 :);
                                                 have q1233 := (Oom.fuse_pos _ _ _ _ _ _ q1232 rfl rfl rfl true _ q1200 q1205 :); have q1243 := (Oom.fuse_pos _ _ _ _ _ _ q1242 rfl rfl rfl true _ q1201 q1205 :);
                                                 have q1253 := (Oom.fuse_pos _ _ _ _ _ _ q1252 rfl rfl rfl true _ q1202 q1205 :); (q1186 q1195 q1196 q1197 q1206 q1207 q1216 q1222 q1233 q1243 q1253 :) :); (Oom.pivot _ _ q1204 q1255 :)
                                               have q1257 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 16) 4 (@Eq.refl Bool true)
                                               let q1259 := Oom.L (Nat.clog 2 c.h)
                                               let q1260 := Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1259 (Oom.dot (Int.ofNat 1) q193 q108))
                                               have q1275 := Oom.fuse_right _ _ _ _ _ _ q74 q80 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1276 := Oom.fuse_both _ _ _ _ _ _ q1275 q193 (Int.negSucc 9999) (Int.ofNat 1) (Int.negSucc 9998) rfl
                                               have q1277 := Oom.fuse_left _ _ _ _ _ _ q1276 q294 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1278 := Oom.fuse_left _ _ _ _ _ _ q1277 q321 (Int.negSucc 103) (Int.negSucc 103) (@Eq.refl ℤ (Int.negSucc 103))
                                               have q1279 := Oom.fuse_left _ _ _ _ _ _ q1278 q510 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1280 := Oom.fuse_left _ _ _ _ _ _ q1279 q629 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1281 := Oom.fuse_left _ _ _ _ _ _ q1280 q843 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1282 := Oom.fuse_left _ _ _ _ _ _ q1281 q933 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1283 := Oom.fuse_left _ _ _ _ _ _ q1282 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1284 := Oom.fuse_cancel _ _ _ _ _ _ q1283 q1259 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1285 := Oom.fuse_both _ _ _ _ _ _ q1284 Oom.dotU (Int.ofNat 9) (Int.ofNat 14) (Int.ofNat 23) rfl
                                               have q1289 := fun (q1258 : Oom.Miss false q1260 → False)
                                                 (q1261 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true q1187 → Oom.Miss true q1188 → Oom.Miss true q1190 → Oom.Miss true q1192 → Oom.Miss true q1193 → Oom.Miss true
                                                 (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.ofNat 1) q1259 q1191)) → Oom.Miss true q1194 → False) (q1262 : Oom.Miss true q633) (q1263 : Oom.Miss true q516) (q1264 : Oom.Miss true q847)
                                                 (q1265 : Oom.Miss true q1187) (q1266 : Oom.Miss true q1188) (q1267 : Oom.Miss true q1190) (q1268 : Oom.Miss true q1192) (q1269 : Oom.Miss true q1193) (q1270 : Oom.Miss true (Oom.dot
                                                 (Int.ofNat 23) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q940))) (q1271 : Oom.Miss true q1194) => have q1273 := (fun (q1272 : Oom.Miss false q1260) => q1258 q1272 :); have q1288 := (fun
                                                 (q1274 : Oom.Holds false q1260) => have q1286 := (Oom.fuse_pos _ _ _ _ _ _ q1285 rfl rfl rfl true _ q1270 q1274 :); (q1261 q1262 q1263 q1264 q1265 q1266 q1267 q1268 q1269 q1286 q1271 :) :);
                                                 (Oom.pivot _ _ q1273 q1288 :)
                                               have q1290 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.h_eq c)))
                                               have q1291 := Oom.fuse_right _ _ _ _ _ _ q68 q80 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1292 := Oom.fuse_right _ _ _ _ _ _ q1291 q193 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               let q1293 := Oom.L (Nat.clog 2 (c.p ^ shield 10000))
                                               have q1294 := Oom.fuse_left _ _ _ _ _ _ q1292 q1293 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1295 := Oom.fuse_cancel _ _ _ _ _ _ q1294 q1259 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1296 := Oom.fuse_both _ _ _ _ _ _ q1295 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) rfl
                                               have q1297 := Oom.fuse_cancel _ _ _ _ _ _ q74 q80 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1298 := Oom.fuse_cancel _ _ _ _ _ _ q1297 q193 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1299 := Oom.fuse_cancel _ _ _ _ _ _ q1298 q1293 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1300 := Oom.fuse_both _ _ _ _ _ _ q1299 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               let q1302 := Oom.L (Nat.clog 2 c.p * shield 10000)
                                               let q1303 := Oom.L (Nat.clog 2 c.p)
                                               have q1306 := fun (q1301 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1302 (Oom.dot (Int.ofNat 1) (Oom.L (shield 10000)) (Oom.dot (Int.ofNat 1) q1303 Oom.dotZ)))))
                                                 (q1304 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1302 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _
                                                 (@Oom.Order.ins _ q1302 _ _ _ (@Oom.Order.step _ _ q1303 _ _ _ rfl) rfl) q1301) q1304
                                               have q1307 := Oom.fuse_left _ _ _ _ _ _ q1292 q1303 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1308 := Oom.fuse_left _ _ _ _ _ _ q1307 (Oom.L (shield 10000)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q1309 := Oom.fuse_cancel _ _ _ _ _ _ q1308 q1302 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1310 := Oom.fuse_both _ _ _ _ _ _ q1309 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
                                               have q1311 := Oom.fuse_left _ _ _ _ _ _ q74 q80 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1312 := Oom.fuse_left _ _ _ _ _ _ q1311 q193 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1313 := Oom.fuse_left _ _ _ _ _ _ q1312 q1303 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1314 := Oom.fuse_cancel _ _ _ _ _ _ q1313 (Oom.L (shield 10000)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1315 := Oom.fuse_both _ _ _ _ _ _ q1314 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) rfl
                                               have q1316 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.p_eq c)))
                                               have q1317 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dp))
                                               have q1318 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.dp_eq c))
                                               let q1320 := Oom.L (c.M * c.S)
                                               let q1321 := Oom.L c.S
                                               have q1323 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.M * c.S))
                                               have q1325 := fun (q1319 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1320 (Oom.dot (Int.ofNat 1) q1321 q108)))) (q1322 : Oom.Miss false (Oom.dot
                                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1320 Oom.dotZ))) => And.left q1323 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1320 _ _ _
                                                 (@Oom.Order.step _ _ q80 q1321 _ q108 rfl) rfl) q1319) q1322
                                               have q1326 := Oom.fuse_cancel _ _ _ _ _ _ q68 q80 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1327 := Oom.fuse_right _ _ _ _ _ _ q1326 q193 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1328 := Oom.fuse_left _ _ _ _ _ _ q1327 q1321 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1329 := Oom.fuse_cancel _ _ _ _ _ _ q1328 q1320 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1330 := Oom.fuse_both _ _ _ _ _ _ q1329 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q1331 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.S_eq c))
                                               have q1332 := Oom.fuse_right _ _ _ _ _ _ q68 q193 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               let q1333 := Oom.L (2 ^ c.dS)
                                               have q1334 := Oom.fuse_left _ _ _ _ _ _ q1332 q1333 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1335 := Oom.fuse_cancel _ _ _ _ _ _ q1334 q1321 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1336 := Oom.fuse_both _ _ _ _ _ _ q1335 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1337 := Oom.fuse_cancel _ _ _ _ _ _ q74 q193 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1338 := Oom.fuse_cancel _ _ _ _ _ _ q1337 q1333 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1339 := Oom.fuse_both _ _ _ _ _ _ q1338 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q1340 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1333 (Oom.dot (Int.ofNat 1) q193 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dS)))
                                               have q1341 := Oom.fuse_pos _ _ _ _ _ _ q1339 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1340
                                               have q1342 := Oom.fuse_neg _ _ _ _ _ _ q1336 rfl rfl rfl false false q1341
                                               have q1343 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1321 (Oom.dot (Int.ofNat 1) q1333 Oom.dotZ)))) _ q1331 q1342
                                               have q1344 := Oom.fuse_cancel _ _ _ _ _ _ q1337 q1321 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1345 := Oom.fuse_both _ _ _ _ _ _ q1344 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q1346 := Oom.fuse_pos _ _ _ _ _ _ q1345 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1343)
                                               have q1347 := Oom.fuse_neg _ _ _ _ _ _ q1330 rfl rfl rfl false false q1346
                                               have q1348 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
                                               have q1349 := Oom.fuse_right _ _ _ _ _ _ q1348 q16 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                               have q1350 := Oom.fuse_left _ _ _ _ _ _ q1349 q80 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q1351 := Oom.fuse_cancel _ _ _ _ _ _ q1350 q101 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1352 := Oom.fuse_both _ _ _ _ _ _ q1351 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q1353 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20)
                                               have q1354 := Oom.fuse_left _ _ _ _ _ _ q1353 q16 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 49999999999999999999999999999999999999999999999999999) rfl
                                               have q1355 := Oom.fuse_cancel _ _ _ _ _ _ q1354 q80 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1356 := Oom.fuse_both _ _ _ _ _ _ q1355 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 59))
                                               have q1357 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000000000000000000000) (Int.ofNat 50000000000000000000000000000000000000000000000000000000000000000000003)
                                               have q1358 := Oom.fuse_cancel _ _ _ _ _ _ q1357 q16 (Int.negSucc 49999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1359 := @Eq.refl ℤ (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000002)
                                               have q1360 := Oom.fuse_both _ _ _ _ _ _ q1358 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1359
                                               have q1361 := Oom.fuse_pos _ _ _ _ _ _ q1360 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q755
                                               have q1364 := fun (q1362 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q80 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))) =>
                                                 Oom.Laws.L_leRow _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q80 _ _ rfl) q1362)
                                               have q1365 := Oom.fuse_left _ _ _ _ _ _ q68 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1366 := Oom.fuse_cancel _ _ _ _ _ _ q1365 q80 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1367 := Oom.fuse_both _ _ _ _ _ _ q1366 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                                               have q1368 := Oom.fuse_cancel _ _ _ _ _ _ q74 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1369 := Oom.fuse_both _ _ _ _ _ _ q1368 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
                                               have q1370 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
                                               have q1371 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) q1370
                                               have q1372 := Oom.fuse_pos _ _ _ _ _ _ q1369 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1371
                                               have q1373 := Oom.fuse_neg _ _ _ _ _ _ q1367 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1372
                                               have q1374 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1364 q1373)
                                               have q1375 := Oom.fuse_pos _ _ _ _ _ _ q1356 rfl rfl rfl true _ q1361 q1374
                                               have q1376 := Oom.fuse_pos _ _ _ _ _ _ q1352 rfl rfl rfl true _ q1375 q757
                                               have q1377 := Oom.fuse_right _ _ _ _ _ _ q1311 q101 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                               have q1378 := Oom.fuse_cancel _ _ _ _ _ _ q1377 q193 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1379 := Oom.fuse_both _ _ _ _ _ _ q1378 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q1380 := Oom.fuse_pos _ _ _ _ _ _ q1379 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1376 q1097
                                               have q1381 := Oom.fuse_cancel _ _ _ _ _ _ q1292 q1320 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1382 := Oom.fuse_both _ _ _ _ _ _ q1381 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q1383 := Oom.fuse_neg _ _ _ _ _ _ q1382 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1380
                                               have q1384 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1325 q1347 q1383)
                                               have q1385 := Oom.fuse_cancel _ _ _ _ _ _ q1298 q1320 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1386 := Oom.fuse_both _ _ _ _ _ _ q1385 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1387 := Oom.fuse_pos _ _ _ _ _ _ q1386 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1384
                                               have q1388 := Oom.fuse_left _ _ _ _ _ _ q1292 q1320 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1389 := Oom.fuse_cancel _ _ _ _ _ _ q1388 (Oom.L c.dp) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1390 := Oom.fuse_both _ _ _ _ _ _ q1389 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1391 := Oom.fuse_neg _ _ _ _ _ _ q1390 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1387
                                               have q1392 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dp) (Oom.dot (Int.ofNat 1) q1320 Oom.dotZ)))) _ q1318 q1391
                                               have q1393 := Oom.fuse_cancel _ _ _ _ _ _ q1298 (Oom.L c.dp) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1394 := Oom.fuse_both _ _ _ _ _ _ q1393 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1395 := Oom.fuse_pos _ _ _ _ _ _ q1394 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1392)
                                               have q1396 := Oom.fuse_left _ _ _ _ _ _ q1292 (Oom.L c.dp) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               let q1397 := Oom.L (Nat.clog 2 (2 ^ c.dp))
                                               have q1398 := Oom.fuse_cancel _ _ _ _ _ _ q1396 q1397 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1399 := Oom.fuse_both _ _ _ _ _ _ q1398 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1400 := Oom.fuse_neg _ _ _ _ _ _ q1399 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1395
                                               have q1401 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1397 (Oom.dot (Int.ofNat 1) (Oom.L c.dp) Oom.dotZ)))) _ q1317 q1400
                                               have q1402 := Oom.fuse_cancel _ _ _ _ _ _ q1298 q1397 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1403 := Oom.fuse_both _ _ _ _ _ _ q1402 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1404 := Oom.fuse_pos _ _ _ _ _ _ q1403 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1401)
                                               have q1405 := Oom.fuse_left _ _ _ _ _ _ q1292 q1397 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1406 := Oom.fuse_cancel _ _ _ _ _ _ q1405 q1303 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1407 := Oom.fuse_both _ _ _ _ _ _ q1406 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1408 := Oom.fuse_neg _ _ _ _ _ _ q1407 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1404
                                               have q1409 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1303 (Oom.dot (Int.ofNat 1) q1397 Oom.dotZ)))) _ q1316 q1408
                                               have q1410 := Oom.fuse_cancel _ _ _ _ _ _ q1298 q1303 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1411 := Oom.fuse_both _ _ _ _ _ _ q1410 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1412 := Oom.fuse_pos _ _ _ _ _ _ q1411 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1409)
                                               have q1413 := Oom.fuse_pos _ _ _ _ _ _ q1315 rfl rfl rfl true _ q1412 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 10000 (@shield_eq _) 14 (@Eq.refl Bool true)))
                                               have q1414 := Oom.fuse_neg _ _ _ _ _ _ q1310 rfl rfl rfl false false q1413
                                               have q1415 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                               have q1416 := Oom.fuse_left _ _ _ _ _ _ q1415 q16 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 499999999999999999999999999999999999999999999999999999) rfl
                                               have q1417 := Oom.fuse_cancel _ _ _ _ _ _ q1416 q80 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1418 := Oom.fuse_both _ _ _ _ _ _ q1417 Oom.dotU (Int.negSucc 14) (Int.negSucc 58) (Int.negSucc 36) (@Eq.refl ℤ (Int.negSucc 73))
                                               have q1419 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000000000000000000) (Int.ofNat 500000000000000000000000000000000000000000000000000000000000000000000037)
                                               have q1420 := Oom.fuse_cancel _ _ _ _ _ _ q1419 q16 (Int.negSucc 499999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1421 := @Eq.refl ℤ (Int.negSucc 500000000000000000000000000000000000000000000000000000000000000000000036)
                                               have q1422 := Oom.fuse_both _ _ _ _ _ _ q1420 Oom.dotU (Int.negSucc 36) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1421
                                               have q1423 := Oom.fuse_pos _ _ _ _ _ _ q1422 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q755
                                               have q1424 := Oom.fuse_pos _ _ _ _ _ _ q1418 rfl rfl rfl true _ q1423 q1374
                                               have q1425 := Oom.fuse_both _ _ _ _ _ _ q1351 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 14) rfl
                                               have q1426 := Oom.fuse_pos _ _ _ _ _ _ q1425 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1424 q757
                                               have q1427 := Oom.fuse_both _ _ _ _ _ _ q1378 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 14) rfl
                                               have q1428 := Oom.fuse_pos _ _ _ _ _ _ q1427 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1426 q1097
                                               have q1429 := Oom.fuse_cancel _ _ _ _ _ _ q1292 q1302 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1430 := Oom.fuse_both _ _ _ _ _ _ q1429 Oom.dotU (Int.negSucc 0) (Int.ofNat 14) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
                                               have q1431 := Oom.fuse_neg _ _ _ _ _ _ q1430 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1428
                                               have q1432 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1306 q1414 q1431)
                                               have q1433 := Oom.fuse_cancel _ _ _ _ _ _ q1298 q1302 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1434 := Oom.fuse_both _ _ _ _ _ _ q1433 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1435 := Oom.fuse_pos _ _ _ _ _ _ q1434 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1432
                                               have q1436 := Oom.fuse_left _ _ _ _ _ _ q1292 q1302 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1437 := Oom.fuse_cancel _ _ _ _ _ _ q1436 q1293 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1438 := Oom.fuse_both _ _ _ _ _ _ q1437 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
                                               have q1439 := Oom.fuse_neg _ _ _ _ _ _ q1438 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1435
                                               have q1440 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1293 (Oom.dot (Int.ofNat 1) q1302 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                 (@Oom.C.pow _ _)) q1439
                                               have q1441 := Oom.fuse_pos _ _ _ _ _ _ q1300 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1440)
                                               have q1442 := Oom.fuse_neg _ _ _ _ _ _ q1296 rfl rfl rfl false false q1441
                                               have q1443 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1259 (Oom.dot (Int.ofNat 1) q1293 Oom.dotZ)))) _ q1290 q1442
                                               let q1445 := Oom.L (Nat.clog 2 f.d)
                                               let q1446 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1445 (Oom.dot (Int.ofNat 1) q1259 Oom.dotZ))
                                               let q1448 := Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.ofNat 1) q1445 q1191)
                                               have q1462 := Oom.fuse_left _ _ _ _ _ _ q1219 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1463 := Oom.fuse_right _ _ _ _ _ _ q1462 q1259 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1464 := Oom.fuse_cancel _ _ _ _ _ _ q1463 q1445 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1465 := Oom.fuse_both _ _ _ _ _ _ q1464 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
                                               have q1469 := fun (q1444 : Oom.Miss false q1446 → False)
                                                 (q1447 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true q1187 → Oom.Miss true q1188 → Oom.Miss true q1190 → Oom.Miss true q1192 → Oom.Miss true q1193 → Oom.Miss true q1448 → Oom.Miss true q1194 → False)
                                                 (q1449 : Oom.Miss true q633) (q1450 : Oom.Miss true q516) (q1451 : Oom.Miss true q847) (q1452 : Oom.Miss true q1187) (q1453 : Oom.Miss true q1188) (q1454 : Oom.Miss true q1190)
                                                 (q1455 : Oom.Miss true q1192) (q1456 : Oom.Miss true q1193) (q1457 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.ofNat 1) q1259 q1191))) (q1458 : Oom.Miss true q1194) =>
                                                 have q1460 := (fun (q1459 : Oom.Miss false q1446) => q1444 q1459 :); have q1468 := (fun (q1461 : Oom.Holds false q1446) =>
                                                 have q1466 := (Oom.fuse_pos _ _ _ _ _ _ q1465 rfl rfl rfl true _ q1457 q1461 :); (q1447 q1449 q1450 q1451 q1452 q1453 q1454 q1455 q1456 q1466 q1458 :) :); (Oom.pivot _ _ q1460 q1468 :)
                                               have q1470 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (@Focus.d_top c f))
                                               let q1472 := Nat.clog 2 q1036
                                               let q1473 := Oom.L q1472
                                               let q1474 := Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q1473 (Oom.dot (Int.ofNat 1) q193 Oom.dotZ))
                                               have q1489 := Oom.fuse_both _ _ _ _ _ _ q74 q193 (Int.negSucc 9999) (Int.ofNat 1) (Int.negSucc 9998) rfl
                                               have q1490 := Oom.fuse_left _ _ _ _ _ _ q1489 q294 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1491 := Oom.fuse_left _ _ _ _ _ _ q1490 q321 (Int.negSucc 103) (Int.negSucc 103) rfl
                                               have q1492 := Oom.fuse_left _ _ _ _ _ _ q1491 q510 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q1493 := Oom.fuse_left _ _ _ _ _ _ q1492 q629 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1494 := Oom.fuse_left _ _ _ _ _ _ q1493 q843 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1495 := Oom.fuse_left _ _ _ _ _ _ q1494 q933 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1496 := Oom.fuse_left _ _ _ _ _ _ q1495 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1497 := Oom.fuse_cancel _ _ _ _ _ _ q1496 q1473 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1498 := Oom.fuse_both _ _ _ _ _ _ q1497 Oom.dotU (Int.ofNat 9) (Int.ofNat 7) (Int.ofNat 16) rfl
                                               have q1502 := fun (q1471 : Oom.Miss false q1474 → False)
                                                 (q1475 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true q1187 → Oom.Miss true q1188 → Oom.Miss true q1190 → Oom.Miss true q1192 → Oom.Miss true q1193 → Oom.Miss true q1448 → Oom.Miss true
                                                 (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.ofNat 1) q1473 q1191)) → False) (q1476 : Oom.Miss true q633) (q1477 : Oom.Miss true q516) (q1478 : Oom.Miss true q847)
                                                 (q1479 : Oom.Miss true q1187) (q1480 : Oom.Miss true q1188) (q1481 : Oom.Miss true q1190) (q1482 : Oom.Miss true q1192) (q1483 : Oom.Miss true q1193) (q1484 : Oom.Miss true q1448)
                                                 (q1485 : Oom.Miss true q1194) => have q1487 := (fun (q1486 : Oom.Miss false q1474) => q1471 q1486 :); have q1501 := (fun (q1488 : Oom.Holds false q1474) =>
                                                 have q1499 := (Oom.fuse_pos _ _ _ _ _ _ q1498 rfl rfl rfl true _ q1485 q1488 :); (q1475 q1476 q1477 q1478 q1479 q1480 q1481 q1482 q1483 q1484 q1499 :) :); (Oom.pivot _ _ q1487 q1501 :)
                                               let q1504 := Oom.L (Nat.clog 2 c.s * shield 104)
                                               let q1505 := Oom.L (Nat.clog 2 c.s)
                                               have q1508 := fun (q1503 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1504 (Oom.dot (Int.ofNat 1) (Oom.L (shield 104)) (Oom.dot (Int.ofNat 1) q1505 Oom.dotZ)))))
                                                 (q1506 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1504 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _
                                                 (@Oom.Order.ins _ q1504 _ _ _ (@Oom.Order.step _ _ q1505 _ _ _ rfl) rfl) q1503) q1506
                                               have q1509 := Oom.fuse_left _ _ _ _ _ _ q1332 q1505 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1510 := Oom.fuse_left _ _ _ _ _ _ q1509 (Oom.L (shield 104)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1511 := Oom.fuse_cancel _ _ _ _ _ _ q1510 q1504 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1512 := Oom.fuse_both _ _ _ _ _ _ q1511 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                               have q1513 := Oom.fuse_left _ _ _ _ _ _ q74 q193 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1514 := Oom.fuse_left _ _ _ _ _ _ q1513 q1505 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1515 := Oom.fuse_cancel _ _ _ _ _ _ q1514 (Oom.L (shield 104)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1516 := Oom.fuse_both _ _ _ _ _ _ q1515 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1517 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.s_eq c)))
                                               have q1518 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.S))
                                               have q1519 := Oom.fuse_left _ _ _ _ _ _ q1332 q1321 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               let q1520 := Oom.L (Nat.clog 2 (2 ^ c.S))
                                               have q1521 := Oom.fuse_cancel _ _ _ _ _ _ q1519 q1520 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1522 := Oom.fuse_both _ _ _ _ _ _ q1521 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1523 := Oom.fuse_neg _ _ _ _ _ _ q1522 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1346
                                               have q1524 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1520 (Oom.dot (Int.ofNat 1) q1321 Oom.dotZ)))) _ q1518 q1523
                                               have q1525 := Oom.fuse_cancel _ _ _ _ _ _ q1337 q1520 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1526 := Oom.fuse_both _ _ _ _ _ _ q1525 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1527 := Oom.fuse_pos _ _ _ _ _ _ q1526 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1524)
                                               have q1528 := Oom.fuse_left _ _ _ _ _ _ q1332 q1520 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1529 := Oom.fuse_cancel _ _ _ _ _ _ q1528 q1505 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1530 := Oom.fuse_both _ _ _ _ _ _ q1529 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1531 := Oom.fuse_neg _ _ _ _ _ _ q1530 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1527
                                               have q1532 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1505 (Oom.dot (Int.ofNat 1) q1520 Oom.dotZ)))) _ q1517 q1531
                                               have q1533 := Oom.fuse_cancel _ _ _ _ _ _ q1337 q1505 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1534 := Oom.fuse_both _ _ _ _ _ _ q1533 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q1535 := Oom.fuse_pos _ _ _ _ _ _ q1534 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1532)
                                               have q1536 := Oom.fuse_pos _ _ _ _ _ _ q1516 rfl rfl rfl true _ q1535 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 104 (shield_eq 104) 7 (@Eq.refl Bool true)))
                                               have q1537 := Oom.fuse_neg _ _ _ _ _ _ q1512 rfl rfl rfl false false q1536
                                               have q1538 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 8)
                                               have q1539 := Oom.fuse_right _ _ _ _ _ _ q1538 q101 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 124999999999999999999999999999999999) rfl
                                               have q1540 := Oom.fuse_cancel _ _ _ _ _ _ q1539 q193 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1541 := Oom.fuse_both _ _ _ _ _ _ q1540 Oom.dotU (Int.negSucc 7) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 7))
                                               have q1542 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 125000000000000000000000000000000000) (Int.ofNat 1)
                                               have q1543 := Oom.fuse_right _ _ _ _ _ _ q1542 q16 (Int.negSucc 999999999999999999) (Int.negSucc 124999999999999999999999999999999999999999999999999999) rfl
                                               have q1544 := Oom.fuse_cancel _ _ _ _ _ _ q1543 q101 (Int.negSucc 124999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1545 := Oom.fuse_both _ _ _ _ _ _ q1544 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q1546 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 125000000000000000000000000000000000000000000000000000) (Int.ofNat 125000000000000000000000000000000000000000000000000000000000000000000001)
                                               have q1547 := Oom.fuse_cancel _ _ _ _ _ _ q1546 q16 (Int.negSucc 124999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1548 := @Eq.refl ℤ (Int.negSucc 125000000000000000000000000000000000000000000000000000000000000000000000)
                                               have q1549 := Oom.fuse_both _ _ _ _ _ _ q1547 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1548
                                               have q1550 := Oom.fuse_pos _ _ _ _ _ _ q1549 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q755
                                               have q1551 := Oom.fuse_pos _ _ _ _ _ _ q1545 rfl rfl rfl true _ q1550 q757
                                               have q1552 := Oom.fuse_pos _ _ _ _ _ _ q1541 rfl rfl rfl true _ q1551 q1097
                                               have q1553 := Oom.fuse_cancel _ _ _ _ _ _ q1332 q1504 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1554 := Oom.fuse_both _ _ _ _ _ _ q1553 Oom.dotU (Int.negSucc 0) (Int.ofNat 7) (Int.negSucc 7) rfl
                                               have q1555 := Oom.fuse_neg _ _ _ _ _ _ q1554 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1552
                                               have q1556 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1508 q1537 q1555)
                                               have q1557 := Oom.fuse_cancel _ _ _ _ _ _ q1337 q1504 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1558 := Oom.fuse_both _ _ _ _ _ _ q1557 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
                                               have q1559 := Oom.fuse_pos _ _ _ _ _ _ q1558 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1556
                                               have q1560 := Oom.fuse_left _ _ _ _ _ _ q1332 q1504 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1561 := Oom.fuse_cancel _ _ _ _ _ _ q1560 q1473 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1562 := Oom.fuse_both _ _ _ _ _ _ q1561 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                               have q1563 := Oom.fuse_neg _ _ _ _ _ _ q1562 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1559
                                               have q1564 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1473 (Oom.dot (Int.ofNat 1) q1504 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1472 _
                                                 (@Oom.C.pow _ _)) q1563
                                               let q1566 := Nat.clog 2 f.d + q1472
                                               let q1567 := Oom.L q1566
                                               let q1568 := Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.ofNat 1) q1567 q1191)
                                               have q1584 := Oom.fuse_right _ _ _ _ _ _ q74 q193 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                               have q1585 := Oom.fuse_right _ _ _ _ _ _ q1584 q294 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1586 := Oom.fuse_right _ _ _ _ _ _ q1585 q321 (Int.negSucc 103) (Int.negSucc 103) rfl
                                               have q1587 := Oom.fuse_right _ _ _ _ _ _ q1586 q510 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1588 := Oom.fuse_right _ _ _ _ _ _ q1587 q629 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1589 := Oom.fuse_right _ _ _ _ _ _ q1588 q843 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1590 := Oom.fuse_right _ _ _ _ _ _ q1589 q933 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1591 := Oom.fuse_right _ _ _ _ _ _ q1590 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1592 := Oom.fuse_left _ _ _ _ _ _ q1591 q1445 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1593 := Oom.fuse_cancel _ _ _ _ _ _ q1592 q1567 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1594 := Oom.fuse_both _ _ _ _ _ _ q1593 Oom.dotU (Int.ofNat 1) (Int.ofNat 8) (Int.ofNat 9) rfl
                                               have q1596 := Oom.fuse_left _ _ _ _ _ _ q1591 q1473 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1597 := Oom.fuse_cancel _ _ _ _ _ _ q1596 q1567 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1598 := Oom.fuse_both _ _ _ _ _ _ q1597 Oom.dotU (Int.ofNat 1) (Int.ofNat 8) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
                                               have q1601 := fun (q1565 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true q1187 → Oom.Miss true q1188 → Oom.Miss true q1190 → Oom.Miss true q1192 → Oom.Miss true q1568 → Oom.Miss true q1193 → False)
                                                 (q1569 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1567 (Oom.dot (Int.ofNat 1) q1445 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                 (Int.negSucc 0) q1567 (Oom.dot (Int.ofNat 1) q1473 Oom.dotZ))) → False) (q1570 : Oom.Miss true q633) (q1571 : Oom.Miss true q516) (q1572 : Oom.Miss true q847) (q1573 : Oom.Miss true q1187)
                                                 (q1574 : Oom.Miss true q1188) (q1575 : Oom.Miss true q1190) (q1576 : Oom.Miss true q1192) (q1577 : Oom.Miss true q1193) (q1578 : Oom.Miss true q1448) (q1579 : Oom.Miss true (Oom.dot
                                                 (Int.ofNat 9) Oom.dotU (Oom.dot (Int.ofNat 1) q1473 q1191))) => have q1582 := (fun (q1580 : Oom.Miss true q1568) => q1565 q1570 q1571 q1572 q1573 q1574 q1575 q1576 q1580 q1577 :);
                                                 have q1600 := (fun (q1583 : Oom.Holds true q1568) => have q1595 := (Oom.fuse_pos _ _ _ _ _ _ q1594 rfl rfl rfl false _ q1578 q1583 :); have q1599 := (Oom.fuse_pos _ _ _ _ _ _ q1598
                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1579 q1583 :); (q1569 q1595 q1599 :) :); (Oom.pivot _ _ q1582 q1600 :)
                                               let q1603 := Oom.L (Nat.clog 2 f.w)
                                               let q1604 := Oom.dot (Int.ofNat 1) q1567 Oom.dotZ
                                               let q1605 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1603 q1604)
                                               let q1607 := Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.ofNat 1) q1603 q1191)
                                               have q1620 := Oom.fuse_right _ _ _ _ _ _ q1462 q1567 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1621 := Oom.fuse_cancel _ _ _ _ _ _ q1620 q1603 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1622 := Oom.fuse_both _ _ _ _ _ _ q1621 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                                               have q1626 := fun (q1602 : Oom.Miss false q1605 → False)
                                                 (q1606 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true q1187 → Oom.Miss true q1188 → Oom.Miss true q1190 → Oom.Miss true q1192 → Oom.Miss true q1607 → Oom.Miss true q1193 → False)
                                                 (q1608 : Oom.Miss true q633) (q1609 : Oom.Miss true q516) (q1610 : Oom.Miss true q847) (q1611 : Oom.Miss true q1187) (q1612 : Oom.Miss true q1188) (q1613 : Oom.Miss true q1190)
                                                 (q1614 : Oom.Miss true q1192) (q1615 : Oom.Miss true q1568) (q1616 : Oom.Miss true q1193) => have q1618 := (fun (q1617 : Oom.Miss false q1605) => q1602 q1617 :); have q1625 := (fun
                                                 (q1619 : Oom.Holds false q1605) => have q1623 := (Oom.fuse_pos _ _ _ _ _ _ q1622 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1615 q1619 :);
                                                 (q1606 q1608 q1609 q1610 q1611 q1612 q1613 q1614 q1623 q1616 :) :); (Oom.pivot _ _ q1618 q1625 :)
                                               have q1627 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (@Focus.w_eq c f))
                                               have q1628 := Oom.fuse_right _ _ _ _ _ _ q68 q1567 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               let q1629 := Oom.L (Nat.clog 2 q1037)
                                               have q1630 := Oom.fuse_left _ _ _ _ _ _ q1628 q1629 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1631 := Oom.fuse_cancel _ _ _ _ _ _ q1630 q1603 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1632 := Oom.fuse_both _ _ _ _ _ _ q1631 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1633 := Oom.fuse_cancel _ _ _ _ _ _ q74 q1567 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1634 := Oom.fuse_cancel _ _ _ _ _ _ q1633 q1629 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1635 := Oom.fuse_both _ _ _ _ _ _ q1634 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1636 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1629 q1604)) (@Oom.Laws.L_leRow _ q1566 (@Oom.C.mul _ q1036))
                                               have q1637 := Oom.fuse_pos _ _ _ _ _ _ q1635 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1636
                                               have q1638 := Oom.fuse_neg _ _ _ _ _ _ q1632 rfl rfl rfl false false q1637
                                               have q1639 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1603 (Oom.dot (Int.ofNat 1) q1629 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1627) q1638
                                               let q1641 := Nat.clog 2 q1013
                                               let q1642 := Oom.L q1641
                                               let q1643 := Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) q1642 q938)
                                               have q1657 := Oom.fuse_right _ _ _ _ _ _ q74 q173 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1658 := Oom.fuse_left _ _ _ _ _ _ q1657 q193 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                               have q1659 := Oom.fuse_left _ _ _ _ _ _ q1658 q294 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1660 := Oom.fuse_left _ _ _ _ _ _ q1659 q321 (Int.negSucc 103) (Int.negSucc 103) (@Eq.refl ℤ (Int.negSucc 103))
                                               have q1661 := Oom.fuse_left _ _ _ _ _ _ q1660 q510 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1662 := Oom.fuse_left _ _ _ _ _ _ q1661 q629 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1663 := Oom.fuse_left _ _ _ _ _ _ q1662 q843 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1664 := Oom.fuse_left _ _ _ _ _ _ q1663 q933 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1665 := Oom.fuse_left _ _ _ _ _ _ q1664 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1666 := Oom.fuse_cancel _ _ _ _ _ _ q1665 q1642 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1667 := Oom.fuse_both _ _ _ _ _ _ q1666 Oom.dotU (Int.ofNat 8) (Int.ofNat 10) (Int.ofNat 18) rfl
                                               have q1671 := fun (q1640 : Oom.Miss false q1643 → False)
                                                 (q1644 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true q1187 → Oom.Miss true q1188 → Oom.Miss true q1190 → Oom.Miss true q1192 → Oom.Miss true q1607 → Oom.Miss true
                                                 (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.ofNat 1) q1642 q1191)) → False) (q1645 : Oom.Miss true q633) (q1646 : Oom.Miss true q516) (q1647 : Oom.Miss true q847)
                                                 (q1648 : Oom.Miss true q1187) (q1649 : Oom.Miss true q1188) (q1650 : Oom.Miss true q1190) (q1651 : Oom.Miss true q1192) (q1652 : Oom.Miss true q1607) (q1653 : Oom.Miss true q1193) =>
                                                 have q1655 := (fun (q1654 : Oom.Miss false q1643) => q1640 q1654 :); have q1670 := (fun (q1656 : Oom.Holds false q1643) =>
                                                 have q1668 := (Oom.fuse_pos _ _ _ _ _ _ q1667 rfl rfl rfl true _ q1653 q1656 :); (q1644 q1645 q1646 q1647 q1648 q1649 q1650 q1651 q1652 q1668 :) :); (Oom.pivot _ _ q1655 q1670 :)
                                               have q1672 := Oom.fuse_right _ _ _ _ _ _ q68 q173 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               let q1673 := Oom.L (Nat.clog 2 c.r0 * shield 1000)
                                               have q1674 := Oom.fuse_left _ _ _ _ _ _ q1672 q1673 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1675 := Oom.fuse_cancel _ _ _ _ _ _ q1674 q1642 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1676 := Oom.fuse_both _ _ _ _ _ _ q1675 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
                                               let q1678 := Oom.L (Nat.clog 2 c.r0)
                                               have q1681 := fun (q1677 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1673 (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000)) (Oom.dot (Int.ofNat 1) q1678 Oom.dotZ)))))
                                                 (q1679 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1673 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _
                                                 (@Oom.Order.ins _ q1673 _ _ _ (@Oom.Order.step _ _ q1678 _ _ _ rfl) rfl) q1677) q1679
                                               have q1682 := Oom.fuse_left _ _ _ _ _ _ q1672 q1678 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1683 := Oom.fuse_left _ _ _ _ _ _ q1682 (Oom.L (shield 1000)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1684 := Oom.fuse_cancel _ _ _ _ _ _ q1683 q1673 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1685 := Oom.fuse_both _ _ _ _ _ _ q1684 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
                                               have q1686 := Oom.fuse_left _ _ _ _ _ _ q74 q173 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1687 := Oom.fuse_left _ _ _ _ _ _ q1686 q1678 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1688 := Oom.fuse_cancel _ _ _ _ _ _ q1687 (Oom.L (shield 1000)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1689 := Oom.fuse_both _ _ _ _ _ _ q1688 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1690 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
                                               have q1691 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.R0))
                                               let q1692 := Oom.L (Nat.clog 2 (2 ^ c.R0))
                                               have q1693 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1692 q938)) q1691
                                               have q1694 := Oom.fuse_cancel _ _ _ _ _ _ q74 q173 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1695 := Oom.fuse_cancel _ _ _ _ _ _ q1694 q1692 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1696 := Oom.fuse_both _ _ _ _ _ _ q1695 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1697 := Oom.fuse_pos _ _ _ _ _ _ q1696 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1693
                                               have q1698 := Oom.fuse_left _ _ _ _ _ _ q1672 q1692 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1699 := Oom.fuse_cancel _ _ _ _ _ _ q1698 q1678 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1700 := Oom.fuse_both _ _ _ _ _ _ q1699 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1701 := Oom.fuse_neg _ _ _ _ _ _ q1700 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1697
                                               have q1702 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1678 (Oom.dot (Int.ofNat 1) q1692 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1690) q1701
                                               have q1703 := Oom.fuse_cancel _ _ _ _ _ _ q1694 q1678 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1704 := Oom.fuse_both _ _ _ _ _ _ q1703 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q1705 := Oom.fuse_pos _ _ _ _ _ _ q1704 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1702)
                                               have q1706 := Oom.fuse_pos _ _ _ _ _ _ q1689 rfl rfl rfl true _ q1705 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1000 (shield_eq 1000) 10 (@Eq.refl Bool true)))
                                               have q1707 := Oom.fuse_neg _ _ _ _ _ _ q1685 rfl rfl rfl false false q1706
                                               have q1708 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 129)
                                               have q1709 := Oom.fuse_cancel _ _ _ _ _ _ q1708 q80 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1710 := Oom.fuse_both _ _ _ _ _ _ q1709 Oom.dotU (Int.negSucc 69) (Int.negSucc 58) (Int.negSucc 0) rfl
                                               have q1711 := Oom.fuse_pos _ _ _ _ _ _ q1710 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1374
                                               let q1713 := Oom.L (shield 1000000000000000000 * c.M)
                                               have q1715 := fun (q1712 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q173 (Oom.dot (Int.negSucc 0) q1713 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.R0_lower c)
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1713 q173 _ _ rfl) q1712)
                                               have q1716 := Oom.fuse_right _ _ _ _ _ _ q68 q80 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1717 := Oom.fuse_left _ _ _ _ _ _ q1716 q1713 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1718 := Oom.fuse_cancel _ _ _ _ _ _ q1717 q173 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1719 := Oom.fuse_both _ _ _ _ _ _ q1718 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                                               have q1724 := fun (q1720 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1713 (Oom.dot (Int.negSucc 0) q80 (Oom.dot (Int.negSucc 0) (Oom.L
                                                 (shield 1000000000000000000)) Oom.dotZ))))) (q1721 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))
                                                 (q1722 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q80 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1713 _ _ _
                                                 (@Oom.Order.step _ _ _ q80 _ _ rfl) rfl) q1720) q1721 q1722
                                               have q1725 := Oom.fuse_cancel _ _ _ _ _ _ q1365 q80 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1726 := Oom.fuse_cancel _ _ _ _ _ _ q1725 q1713 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1727 := Oom.fuse_both _ _ _ _ _ _ q1726 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                                               have q1728 := Oom.fuse_neg _ _ _ _ _ _ q1727 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1372
                                               have q1729 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 60)
                                               have q1730 := Oom.fuse_cancel _ _ _ _ _ _ q1729 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1731 := Oom.fuse_both _ _ _ _ _ _ q1730 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
                                               have q1732 := Oom.fuse_pos _ _ _ _ _ _ q1731 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1371
                                               let q1733 := Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) q1713 (Oom.dot (Int.negSucc 0) q80 Oom.dotZ))
                                               have q1734 := Oom.FM.Forward.constImp (Oom.Miss false q1733) _ q1732
                                               have q1735 := Oom.fuse_cancel _ _ _ _ _ _ q1729 q80 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1736 := Oom.fuse_both _ _ _ _ _ _ q1735 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
                                               have q1737 := Oom.fuse_pos _ _ _ _ _ _ q1736 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1374
                                               have q1738 := Oom.FM.Forward.constImp (Oom.Miss false q1733) _ q1737
                                               have q1739 := Oom.FM.Forward.lift3 _ _ _ _ q1724 q1728 q1734 q1738
                                               have q1740 := Oom.fuse_cancel _ _ _ _ _ _ q74 q80 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1741 := Oom.fuse_cancel _ _ _ _ _ _ q1740 q1713 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1742 := Oom.fuse_both _ _ _ _ _ _ q1741 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
                                               have q1743 := Oom.fuse_pos _ _ _ _ _ _ q1742 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1739)
                                               have q1744 := Oom.fuse_neg _ _ _ _ _ _ q1719 rfl rfl rfl false false q1743
                                               have q1745 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1715 q1744)
                                               have q1746 := Oom.fuse_right _ _ _ _ _ _ q74 q80 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1747 := Oom.fuse_cancel _ _ _ _ _ _ q1746 q173 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1748 := Oom.fuse_both _ _ _ _ _ _ q1747 Oom.dotU (Int.negSucc 10) (Int.negSucc 58) (Int.negSucc 69) rfl
                                               have q1749 := Oom.fuse_pos _ _ _ _ _ _ q1748 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1711 q1745
                                               have q1750 := Oom.fuse_cancel _ _ _ _ _ _ q1672 q1673 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1751 := Oom.fuse_both _ _ _ _ _ _ q1750 Oom.dotU (Int.negSucc 0) (Int.ofNat 10) (Int.negSucc 10) rfl
                                               have q1752 := Oom.fuse_neg _ _ _ _ _ _ q1751 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1749
                                               have q1753 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1681 q1707 q1752)
                                               have q1754 := Oom.fuse_cancel _ _ _ _ _ _ q1694 q1673 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1755 := Oom.fuse_both _ _ _ _ _ _ q1754 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) rfl
                                               have q1756 := Oom.fuse_pos _ _ _ _ _ _ q1755 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1753
                                               have q1757 := Oom.fuse_neg _ _ _ _ _ _ q1676 rfl rfl rfl false false q1756
                                               have q1758 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1642 (Oom.dot (Int.ofNat 1) q1673 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1641 _
                                                 (@Oom.C.pow _ _)) q1757
                                               let q1760 := Nat.clog 2 f.w + q1641
                                               let q1761 := Oom.L q1760
                                               let q1762 := Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.ofNat 1) q1761 q1191)
                                               have q1777 := Oom.fuse_left _ _ _ _ _ _ q1591 q1603 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1778 := Oom.fuse_cancel _ _ _ _ _ _ q1777 q1761 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1779 := Oom.fuse_both _ _ _ _ _ _ q1778 Oom.dotU (Int.ofNat 1) (Int.ofNat 7) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                                               have q1781 := Oom.fuse_left _ _ _ _ _ _ q1591 q1642 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1782 := Oom.fuse_cancel _ _ _ _ _ _ q1781 q1761 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1783 := Oom.fuse_both _ _ _ _ _ _ q1782 Oom.dotU (Int.ofNat 1) (Int.ofNat 7) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
                                               have q1786 := fun (q1759 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true q1187 → Oom.Miss true q1188 → Oom.Miss true q1190 → Oom.Miss true q1192 → Oom.Miss true q1762 → False)
                                                 (q1763 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1761 (Oom.dot (Int.ofNat 1) q1603 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                 (Int.negSucc 0) q1761 (Oom.dot (Int.ofNat 1) q1642 Oom.dotZ))) → False) (q1764 : Oom.Miss true q633) (q1765 : Oom.Miss true q516) (q1766 : Oom.Miss true q847) (q1767 : Oom.Miss true q1187)
                                                 (q1768 : Oom.Miss true q1188) (q1769 : Oom.Miss true q1190) (q1770 : Oom.Miss true q1192) (q1771 : Oom.Miss true q1607) (q1772 : Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot
                                                 (Int.ofNat 1) q1642 q1191))) => have q1775 := (fun (q1773 : Oom.Miss true q1762) => q1759 q1764 q1765 q1766 q1767 q1768 q1769 q1770 q1773 :); have q1785 := (fun
                                                 (q1776 : Oom.Holds true q1762) => have q1780 := (Oom.fuse_pos _ _ _ _ _ _ q1779 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1771 q1776 :);
                                                 have q1784 := (Oom.fuse_pos _ _ _ _ _ _ q1783 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1772 q1776 :); (q1763 q1780 q1784 :) :); (Oom.pivot _ _ q1775 q1785 :)
                                               let q1788 := Oom.L (Nat.clog 2 (spool f))
                                               let q1789 := Oom.dot (Int.ofNat 1) q1761 Oom.dotZ
                                               let q1790 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1788 q1789)
                                               let q1792 := Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.ofNat 1) q1788 q1191)
                                               have q1804 := Oom.fuse_right _ _ _ _ _ _ q1462 q1761 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1805 := Oom.fuse_cancel _ _ _ _ _ _ q1804 q1788 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1806 := Oom.fuse_both _ _ _ _ _ _ q1805 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                               have q1810 := fun (q1787 : Oom.Miss false q1790 → False)
                                                 (q1791 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true q1187 → Oom.Miss true q1188 → Oom.Miss true q1190 → Oom.Miss true q1192 → Oom.Miss true q1792 → False)
                                                 (q1793 : Oom.Miss true q633) (q1794 : Oom.Miss true q516) (q1795 : Oom.Miss true q847) (q1796 : Oom.Miss true q1187) (q1797 : Oom.Miss true q1188) (q1798 : Oom.Miss true q1190)
                                                 (q1799 : Oom.Miss true q1192) (q1800 : Oom.Miss true q1762) => have q1802 := (fun (q1801 : Oom.Miss false q1790) => q1787 q1801 :); have q1809 := (fun (q1803 : Oom.Holds false q1790) =>
                                                 have q1807 := (Oom.fuse_pos _ _ _ _ _ _ q1806 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1800 q1803 :);
                                                 (q1791 q1793 q1794 q1795 q1796 q1797 q1798 q1799 q1807 :) :); (Oom.pivot _ _ q1802 q1809 :)
                                               have q1811 := Oom.fuse_right _ _ _ _ _ _ q68 q1761 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               let q1812 := Oom.L (Nat.clog 2 q1014)
                                               have q1813 := Oom.fuse_left _ _ _ _ _ _ q1811 q1812 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1814 := Oom.fuse_cancel _ _ _ _ _ _ q1813 q1788 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1815 := Oom.fuse_both _ _ _ _ _ _ q1814 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1816 := Oom.fuse_cancel _ _ _ _ _ _ q74 q1761 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1817 := Oom.fuse_cancel _ _ _ _ _ _ q1816 q1812 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1818 := Oom.fuse_both _ _ _ _ _ _ q1817 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1819 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1812 q1789)) (@Oom.Laws.L_leRow _ q1760 (@Oom.C.mul _ q1013))
                                               have q1820 := Oom.fuse_pos _ _ _ _ _ _ q1818 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1819
                                               have q1821 := Oom.fuse_neg _ _ _ _ _ _ q1815 rfl rfl rfl false false q1820
                                               have q1822 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1788 (Oom.dot (Int.ofNat 1) q1812 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                 (@Oom.Push.cLog _ q1014 (@Oom.eq_le _ q1014 (@Eq.refl ℕ q1014)))) q1821
                                               let q1825 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) q1191
                                               have q1839 := fun (q1823 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ)) → False)
                                                 (q1824 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true q1187 → Oom.Miss true q1188 → Oom.Miss true q1190 → Oom.Miss true (Oom.dot
                                                 (Int.ofNat 7) Oom.dotU q1825) → Oom.Miss true q1792 → False) (q1826 : Oom.Miss true q633) (q1827 : Oom.Miss true q516) (q1828 : Oom.Miss true q847) (q1829 : Oom.Miss true q1187)
                                                 (q1830 : Oom.Miss true q1188) (q1831 : Oom.Miss true q1190) (q1832 : Oom.Miss true q1192) (q1833 : Oom.Miss true q1792) => have q1835 := (fun (q1834 : Oom.Miss false (Oom.dot
                                                 (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) => q1823 q1834 :); have q1838 := (fun (q1836 : Oom.Holds false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                 (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) => q1824 q1826 q1827 q1828 q1829 q1830 q1831 (@Oom.fuse_pos _ _ _ _ _ q1192 (@Oom.fuse_both _ _ _ q1825 _ q1191
                                                 (@Oom.fuse_cancel _ _ _ q1191 _ q1191 q1462 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1832 q1836) q1833 :);
                                                 (Oom.pivot _ _ q1835 q1838 :)
                                               have q1840 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                               have q1841 := Oom.fuse_left _ _ _ _ _ _ q68 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1842 := Oom.fuse_cancel _ _ _ _ _ _ q1841 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q1843 := Oom.fuse_both _ _ _ _ _ _ q1842 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1844 := Oom.fuse_cancel _ _ _ _ _ _ q74 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1845 := Oom.fuse_both _ _ _ _ _ _ q1844 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                               have q1846 := Oom.fuse_pos _ _ _ _ _ _ q1845 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                               have q1847 := Oom.fuse_neg _ _ _ _ _ _ q1843 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1846
                                               have q1848 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _
                                                 (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q1840)) q1847
                                               let q1850 := Oom.dot (Int.ofNat 6) Oom.dotU q1825
                                               let q1851 := max (Nat.clog 2 (spool f)) (Nat.clog 2 1)
                                               let q1852 := Oom.L q1851
                                               let q1853 := Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.ofNat 1) q1852 q1191)
                                               have q1868 := Oom.fuse_left _ _ _ _ _ _ q1591 q1788 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1869 := Oom.fuse_cancel _ _ _ _ _ _ q1868 q1852 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1870 := Oom.fuse_both _ _ _ _ _ _ q1869 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                               have q1872 := Oom.fuse_left _ _ _ _ _ _ q1591 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1873 := Oom.fuse_cancel _ _ _ _ _ _ q1872 q1852 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1874 := Oom.fuse_both _ _ _ _ _ _ q1873 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                               have q1877 := fun (q1849 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true q1187 → Oom.Miss true q1188 → Oom.Miss true q1190 → Oom.Miss true q1850 → Oom.Miss true q1853 → False)
                                                 (q1854 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1852 (Oom.dot (Int.ofNat 1) q1788 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                 (Int.negSucc 0) q1852 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) → False) (q1855 : Oom.Miss true q633) (q1856 : Oom.Miss true q516) (q1857 : Oom.Miss true q847)
                                                 (q1858 : Oom.Miss true q1187) (q1859 : Oom.Miss true q1188) (q1860 : Oom.Miss true q1190) (q1861 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q1825)) (q1862 : Oom.Miss true q1792) =>
                                                 have q1864 := (Oom.weaken true true (Int.ofNat 6) (Int.ofNat 7) q1825 rfl q1861 :); have q1866 := (fun (q1863 : Oom.Miss true q1853) =>
                                                 q1849 q1855 q1856 q1857 q1858 q1859 q1860 q1864 q1863 :); have q1876 := (fun (q1867 : Oom.Holds true q1853) => have q1871 := (Oom.fuse_pos _ _ _ _ _ _ q1870 (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1862 q1867 :); have q1875 := (Oom.fuse_pos _ _ _ _ _ _ q1874 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) false _ q1861 q1867 :); (q1854 q1871 q1875 :) :); (Oom.pivot _ _ q1866 q1876 :)
                                               let q1879 := q1851 + 1
                                               let q1880 := Oom.L q1879
                                               let q1881 := Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q1880 q1191)
                                               let q1882 := Oom.dot (Int.ofNat 6) Oom.dotU q1189
                                               have q1897 := Oom.fuse_left _ _ _ _ _ _ q1591 q1852 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1898 := Oom.fuse_cancel _ _ _ _ _ _ q1897 q1880 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1899 := Oom.fuse_both _ _ _ _ _ _ q1898 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                                               have q1901 := Oom.fuse_left _ _ _ _ _ _ q1587 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1902 := Oom.fuse_right _ _ _ _ _ _ q1901 q629 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1903 := Oom.fuse_right _ _ _ _ _ _ q1902 q843 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q1904 := Oom.fuse_right _ _ _ _ _ _ q1903 q933 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q1905 := Oom.fuse_right _ _ _ _ _ _ q1904 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1906 := Oom.fuse_cancel _ _ _ _ _ _ q1905 q1880 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q1907 := Oom.fuse_both _ _ _ _ _ _ q1906 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.ofNat 7) rfl
                                               have q1910 := fun (q1878 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true q1187 → Oom.Miss true q1188 → Oom.Miss true q1881 → Oom.Miss true q1882 → Oom.Miss true q1850 → False)
                                                 (q1883 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1880 (Oom.dot (Int.ofNat 1) q1852 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                 (Int.negSucc 0) q1880 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q1884 : Oom.Miss true q633) (q1885 : Oom.Miss true q516) (q1886 : Oom.Miss true q847)
                                                 (q1887 : Oom.Miss true q1187) (q1888 : Oom.Miss true q1188) (q1889 : Oom.Miss true q1190) (q1890 : Oom.Miss true q1850) (q1891 : Oom.Miss true q1853) => have q1893 := (Oom.weaken true true
                                                 (Int.ofNat 6) (Int.ofNat 7) q1189 rfl q1889 :); have q1895 := (fun (q1892 : Oom.Miss true q1881) => q1878 q1884 q1885 q1886 q1887 q1888 q1892 q1893 q1890 :); have q1909 := (fun
                                                 (q1896 : Oom.Holds true q1881) => have q1900 := (Oom.fuse_pos _ _ _ _ _ _ q1899 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1891 q1896 :);
                                                 have q1908 := (Oom.fuse_pos _ _ _ _ _ _ q1907 rfl rfl rfl false _ q1889 q1896 :); (q1883 q1900 q1908 :) :); (Oom.pivot _ _ q1895 q1909 :)
                                               let q1912 := Nat.clog 2 q10
                                               let q1913 := Oom.L q1912
                                               let q1914 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1913 (Oom.dot (Int.ofNat 1) q1880 Oom.dotZ))
                                               let q1916 := Oom.dot (Int.ofNat 1) q1913 q1191
                                               have q1928 := Oom.fuse_right _ _ _ _ _ _ q1462 q1880 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1929 := Oom.fuse_cancel _ _ _ _ _ _ q1928 q1913 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q1930 := Oom.fuse_both _ _ _ _ _ _ q1929 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
                                               have q1934 := fun (q1911 : Oom.Miss false q1914 → False) (q1915 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true q1187 → Oom.Miss true q1188 → Oom.Miss true
                                                 (Oom.dot (Int.ofNat 6) Oom.dotU q1916) → Oom.Miss true q1882 → Oom.Miss true q1850 → False) (q1917 : Oom.Miss true q633) (q1918 : Oom.Miss true q516) (q1919 : Oom.Miss true q847)
                                                 (q1920 : Oom.Miss true q1187) (q1921 : Oom.Miss true q1188) (q1922 : Oom.Miss true q1881) (q1923 : Oom.Miss true q1882) (q1924 : Oom.Miss true q1850) => have q1926 := (fun
                                                 (q1925 : Oom.Miss false q1914) => q1911 q1925 :); have q1933 := (fun (q1927 : Oom.Holds false q1914) => have q1931 := (Oom.fuse_pos _ _ _ _ _ _ q1930 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) true _ q1922 q1927 :); (q1915 q1917 q1918 q1919 q1920 q1921 q1931 q1923 q1924 :) :); (Oom.pivot _ _ q1926 q1933 :)
                                               let q1936 := Oom.dot (Int.ofNat 5) Oom.dotU q1916
                                               let q1937 := max q1912 (Nat.clog 2 1)
                                               let q1938 := Oom.L q1937
                                               let q1939 := Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q1938 q1191)
                                               have q1954 := Oom.fuse_left _ _ _ _ _ _ q1591 q1913 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1955 := Oom.fuse_cancel _ _ _ _ _ _ q1954 q1938 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1956 := Oom.fuse_both _ _ _ _ _ _ q1955 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
                                               have q1960 := fun (q1935 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true q1187 → Oom.Miss true q1188 → Oom.Miss true q1936 → Oom.Miss true q1939 → Oom.Miss true q1882 → False)
                                                 (q1940 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1938 (Oom.dot (Int.ofNat 1) q1913 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                 (Int.negSucc 0) q1938 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) → False) (q1941 : Oom.Miss true q633) (q1942 : Oom.Miss true q516) (q1943 : Oom.Miss true q847)
                                                 (q1944 : Oom.Miss true q1187) (q1945 : Oom.Miss true q1188) (q1946 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q1916)) (q1947 : Oom.Miss true q1882) (q1948 : Oom.Miss true q1850) =>
                                                 have q1950 := (Oom.weaken true true (Int.ofNat 5) (Int.ofNat 6) q1916 rfl q1946 :); have q1952 := (fun (q1949 : Oom.Miss true q1939) =>
                                                 q1935 q1941 q1942 q1943 q1944 q1945 q1950 q1949 q1947 :); have q1959 := (fun (q1953 : Oom.Holds true q1939) => have q1957 := (Oom.fuse_pos _ _ _ _ _ _ q1956 (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1946 q1953 :); (q1940 q1957 (@Oom.fuse_pos _ _ _ _ q1939 q1850 (@Oom.fuse_both _ _ _ _ _ q1825
                                                 (@Oom.fuse_cancel _ _ _ _ q1191 q1825 q1872 q1938 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 6))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) _ _ q1948 q1953) :) :); (Oom.pivot _ _ q1952 q1959 :)
                                               let q1962 := q1937 + 1
                                               let q1963 := Oom.L q1962
                                               let q1964 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1963 q1191)
                                               have q1977 := Oom.fuse_left _ _ _ _ _ _ q1591 q1938 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q1978 := Oom.fuse_cancel _ _ _ _ _ _ q1977 q1963 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q1979 := Oom.fuse_both _ _ _ _ _ _ q1978 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
                                               have q1983 := fun (q1961 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true q1187 → Oom.Miss true q1188 → Oom.Miss true q1936 → Oom.Miss true q1964 → False)
                                                 (q1965 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1963 (Oom.dot (Int.ofNat 1) q1938 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                 (Int.negSucc 0) q1963 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q1966 : Oom.Miss true q633) (q1967 : Oom.Miss true q516) (q1968 : Oom.Miss true q847)
                                                 (q1969 : Oom.Miss true q1187) (q1970 : Oom.Miss true q1188) (q1971 : Oom.Miss true q1936) (q1972 : Oom.Miss true q1939) (q1973 : Oom.Miss true q1882) => have q1975 := (fun
                                                 (q1974 : Oom.Miss true q1964) => q1961 q1966 q1967 q1968 q1969 q1970 q1971 q1974 :); have q1982 := (fun (q1976 : Oom.Holds true q1964) => have q1980 := (Oom.fuse_pos _ _ _ _ _ _ q1979
                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1972 q1976 :); (q1965 q1980 (@Oom.fuse_pos _ _ _ _ q1964 q1882 (@Oom.fuse_both _ _ _ _ _ q1189
                                                 (@Oom.fuse_cancel _ _ _ _ q1191 q1189 q1905 q1963 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 6))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) _ _ q1973 q1976) :) :); (Oom.pivot _ _ q1975 q1982 :)
                                               let q1985 := Nat.clog 2 (q10 + 1)
                                               let q1986 := Oom.L q1985
                                               let q1987 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1986 (Oom.dot (Int.ofNat 1) q1963 Oom.dotZ))
                                               have q1999 := Oom.fuse_right _ _ _ _ _ _ q1462 q1963 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2000 := Oom.fuse_cancel _ _ _ _ _ _ q1999 q1986 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q2001 := Oom.fuse_both _ _ _ _ _ _ q2000 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                                               have q2004 := fun (q1984 : Oom.Miss false q1987 → False)
                                                 (q1988 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true q1187 → Oom.Miss true q1188 → Oom.Miss true q1936 → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU
                                                 (Oom.dot (Int.ofNat 1) q1986 q1191)) → False) (q1989 : Oom.Miss true q633) (q1990 : Oom.Miss true q516) (q1991 : Oom.Miss true q847) (q1992 : Oom.Miss true q1187)
                                                 (q1993 : Oom.Miss true q1188) (q1994 : Oom.Miss true q1936) (q1995 : Oom.Miss true q1964) => have q1997 := (fun (q1996 : Oom.Miss false q1987) => q1984 q1996 :); have q2003 := (fun
                                                 (q1998 : Oom.Holds false q1987) => have q2002 := (Oom.fuse_pos _ _ _ _ _ _ q2001 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1995 q1998 :);
                                                 (q1988 q1989 q1990 q1991 q1992 q1993 q1994 q2002 :) :); (Oom.pivot _ _ q1997 q2003 :)
                                               let q2006 := max q1912 q1985
                                               let q2007 := Oom.L q2006
                                               let q2008 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q2007 q1191)
                                               have q2020 := Oom.fuse_left _ _ _ _ _ _ q1591 q1986 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2021 := Oom.fuse_cancel _ _ _ _ _ _ q2020 q2007 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2022 := Oom.fuse_both _ _ _ _ _ _ q2021 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                                               have q2026 := fun (q2005 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true q1187 → Oom.Miss true q1188 → Oom.Miss true q2008 → False) (q2009 : Oom.Miss false
                                                 (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2007 (Oom.dot (Int.ofNat 1) q1913 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2007
                                                 (Oom.dot (Int.ofNat 1) q1986 Oom.dotZ))) → False) (q2010 : Oom.Miss true q633) (q2011 : Oom.Miss true q516) (q2012 : Oom.Miss true q847) (q2013 : Oom.Miss true q1187)
                                                 (q2014 : Oom.Miss true q1188) (q2015 : Oom.Miss true q1936) (q2016 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1986 q1191))) => have q2018 := (fun
                                                 (q2017 : Oom.Miss true q2008) => q2005 q2010 q2011 q2012 q2013 q2014 q2017 :); have q2025 := (fun (q2019 : Oom.Holds true q2008) => have q2023 := (Oom.fuse_pos _ _ _ _ _ _ q2022
                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2016 q2019 :); (q2009 (@Oom.fuse_pos _ _ _ _ q2008 q1936 (@Oom.fuse_both _ _ _ _ _ q1916
                                                 (@Oom.fuse_cancel _ _ _ _ q1191 q1916 q1954 q2007 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 5))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) _ _ q2015 q2019) q2023 :) :); (Oom.pivot _ _ q2018 q2025 :)
                                               let q2028 := 16 * q2006
                                               let q2029 := Oom.L q2028
                                               let q2030 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q2029 q936)
                                               have q2041 := Oom.fuse_left _ _ _ _ _ _ q1590 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2042 := Oom.fuse_left _ _ _ _ _ _ q2041 q2007 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2043 := Oom.fuse_cancel _ _ _ _ _ _ q2042 q2029 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2044 := Oom.fuse_both _ _ _ _ _ _ q2043 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                                               have q2047 := Oom.fuse_cancel _ _ _ _ _ _ q1590 q2029 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2048 := Oom.fuse_both _ _ _ _ _ _ q2047 Oom.dotU (Int.negSucc 0) (Int.ofNat 5) (Int.ofNat 4) rfl
                                               have q2051 := fun (q2027 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true q1187 → Oom.Miss true q1188 → Oom.Miss true q2030 → False) (q2031 : Oom.Miss false
                                                 (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2029 (Oom.dot (Int.ofNat 1) q2007 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                                                 (Oom.dot (Int.negSucc 0) q2029 Oom.dotZ)) → False) (q2032 : Oom.Miss true q633) (q2033 : Oom.Miss true q516) (q2034 : Oom.Miss true q847) (q2035 : Oom.Miss true q1187)
                                                 (q2036 : Oom.Miss true q1188) (q2037 : Oom.Miss true q2008) => have q2039 := (fun (q2038 : Oom.Miss true q2030) => q2027 q2032 q2033 q2034 q2035 q2036 q2038 :);
                                                 have q2046 := (Oom.weaken true true (Int.ofNat 4) (Int.ofNat 6) q936 rfl q2035 :); have q2050 := (fun (q2040 : Oom.Holds true q2030) =>
                                                 have q2045 := (Oom.fuse_pos _ _ _ _ _ _ q2044 rfl rfl rfl false _ q2037 q2040 :); have q2049 := (Oom.fuse_pos _ _ _ _ _ _ q2048 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) false _ q2046 q2040 :); (q2031 q2045 q2049 :) :); (Oom.pivot _ _ q2039 q2050 :)
                                               let q2053 := 0 + (0 + 0 + 0) + q2028
                                               let q2054 := Oom.L q2053
                                               let q2055 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2054 (Oom.dot (Int.ofNat 1) q2029 Oom.dotZ))
                                               let q2057 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q2054 q936)
                                               have q2067 := Oom.fuse_right _ _ _ _ _ _ q1219 q2029 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2068 := Oom.fuse_cancel _ _ _ _ _ _ q2067 q2054 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q2069 := Oom.fuse_both _ _ _ _ _ _ q2068 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                                               have q2072 := fun (q2052 : Oom.Miss false q2055 → False)
                                                 (q2056 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true q1187 → Oom.Miss true q1188 → Oom.Miss true q2057 → False) (q2058 : Oom.Miss true q633)
                                                 (q2059 : Oom.Miss true q516) (q2060 : Oom.Miss true q847) (q2061 : Oom.Miss true q1187) (q2062 : Oom.Miss true q1188) (q2063 : Oom.Miss true q2030) => have q2065 := (fun
                                                 (q2064 : Oom.Miss false q2055) => q2052 q2064 :); have q2071 := (fun (q2066 : Oom.Holds false q2055) => have q2070 := (Oom.fuse_pos _ _ _ _ _ _ q2069 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) true _ q2063 q2066 :); (q2056 q2058 q2059 q2060 q2061 q2062 q2070 :) :); (Oom.pivot _ _ q2065 q2071 :)
                                               have q2073 := And.right (And.right (@Oom.Laws.L_add_up _ q2028 q2053 rfl))
                                               have q2074 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + (0 + 0 + 0)))
                                               have q2075 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0)))
                                               have q2076 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                               have q2077 := Oom.fuse_both _ _ _ _ _ _ q1844 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2078 := Oom.fuse_pos _ _ _ _ _ _ q2077 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                               have q2079 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q2078
                                               have q2080 := Oom.fuse_cancel _ _ _ _ _ _ q1841 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2081 := Oom.fuse_both _ _ _ _ _ _ q2080 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2082 := Oom.fuse_neg _ _ _ _ _ _ q2081 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1846
                                               have q2083 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                 (And.right q2076) q2082 q2079
                                               have q2084 := Oom.fuse_cancel _ _ _ _ _ _ q74 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q2085 := Oom.fuse_both _ _ _ _ _ _ q2084 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2086 := Oom.fuse_pos _ _ _ _ _ _ q2085 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2083)
                                               have q2087 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) Oom.dotZ))) _ q2086
                                               have q2088 := Oom.fuse_cancel _ _ _ _ _ _ q1841 (Oom.L (0 + 0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2089 := Oom.fuse_both _ _ _ _ _ _ q2088 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q2090 := Oom.fuse_neg _ _ _ _ _ _ q2089 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1846
                                               have q2091 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                 (And.right q2075) q2090 q2087
                                               have q2092 := Oom.fuse_cancel _ _ _ _ _ _ q74 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q2093 := Oom.fuse_both _ _ _ _ _ _ q2092 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2094 := Oom.fuse_pos _ _ _ _ _ _ q2093 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2091)
                                               have q2095 := Oom.fuse_left _ _ _ _ _ _ q68 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2096 := Oom.fuse_cancel _ _ _ _ _ _ q2095 (Oom.L (0 + (0 + 0 + 0))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2097 := Oom.fuse_both _ _ _ _ _ _ q2096 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q2098 := Oom.fuse_neg _ _ _ _ _ _ q2097 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2094
                                               have q2099 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + (0 + 0 + 0))) (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0 + 0)) Oom.dotZ)))) _ _
                                                 (And.right (And.right q2074)) q2098 (@Oom.FM.Forward.constImp _ _ q2078)
                                               have q2100 := Oom.fuse_cancel _ _ _ _ _ _ q74 (Oom.L (0 + (0 + 0 + 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q2101 := Oom.fuse_both _ _ _ _ _ _ q2100 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q2102 := Oom.fuse_pos _ _ _ _ _ _ q2101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2099)
                                               have q2103 := Oom.FM.Forward.constImp (Oom.Miss false q2055) _ q2102
                                               have q2104 := Oom.FM.Forward.lift2 (Oom.Miss false q2055) _ _ q2073 (@Oom.FM.Forward.trivialImp _) q2103
                                               let q2107 := Oom.dot (Int.ofNat 3) Oom.dotU q936
                                               have q2120 := fun (q2105 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 2 * width Bool)) Oom.dotZ)) → False)
                                                 (q2106 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true q2107 → Oom.Miss true q1188 → Oom.Miss true q2057 → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU
                                                 (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0 + 2 * width Bool)) q936)) → False) (q2108 : Oom.Miss true q633) (q2109 : Oom.Miss true q516) (q2110 : Oom.Miss true q847) (q2111 : Oom.Miss true q1187)
                                                 (q2112 : Oom.Miss true q1188) (q2113 : Oom.Miss true q2057) => have q2115 := (fun (q2114 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L
                                                 (0 + 0 + 2 * width Bool)) Oom.dotZ))) => q2105 q2114 :); have q2117 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 6) q936 rfl q2111 :); have q2119 := (fun (q2116 : Oom.Holds false
                                                 (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 2 * width Bool)) Oom.dotZ))) => q2106 q2108 q2109 q2110 q2117 q2112 q2113 (@Oom.fuse_pos _ _ _ _ _ q1187
                                                 (@Oom.fuse_both _ _ _ _ _ q936 (@Oom.fuse_cancel _ _ _ q936 _ q936 q1219 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 6))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) _ _ q2111 q2116) :); (Oom.pivot _ _ q2115 q2119 :)
                                               have q2121 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 2 * width Bool))
                                               have q2124 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (2 * width Bool))
                                               have q2126 := fun (q2122 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 * width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1)
                                                 (Oom.L 2) Oom.dotZ))))) (q2123 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 * width Bool)) Oom.dotZ))) => And.left q2124 (@Oom.Order.restore _ _ _ _
                                                 (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q2122) q2123
                                               have q2127 := Oom.fuse_left _ _ _ _ _ _ q68 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2128 := Oom.fuse_left _ _ _ _ _ _ q2127 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2129 := Oom.fuse_cancel _ _ _ _ _ _ q2128 (Oom.L (2 * width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2130 := Oom.fuse_both _ _ _ _ _ _ q2129 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q2131 := Oom.fuse_left _ _ _ _ _ _ q68 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2132 := Oom.fuse_cancel _ _ _ _ _ _ q2131 (Oom.L (width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2133 := Oom.fuse_both _ _ _ _ _ _ q2132 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q2134 := Oom.fuse_cancel _ _ _ _ _ _ q74 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q2135 := Oom.fuse_both _ _ _ _ _ _ q2134 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q2136 := Oom.fuse_pos _ _ _ _ _ _ q2135 rfl rfl rfl true _ Oom.miss_zero q762
                                               have q2137 := Oom.fuse_neg _ _ _ _ _ _ q2133 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2136
                                               have q2138 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _
                                                 (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ width_bool)) q2137
                                               have q2139 := Oom.fuse_left _ _ _ _ _ _ q74 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2140 := Oom.fuse_cancel _ _ _ _ _ _ q2139 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q2141 := Oom.fuse_both _ _ _ _ _ _ q2140 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q2142 := Oom.fuse_cancel _ _ _ _ _ _ q74 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q2143 := Oom.fuse_both _ _ _ _ _ _ q2142 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                               have q2144 := Oom.fuse_pos _ _ _ _ _ _ q2143 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
                                               have q2145 := Oom.fuse_pos _ _ _ _ _ _ q2141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2144 (Oom.FM.Forward.toHolds _ _ q2138)
                                               have q2146 := Oom.fuse_neg _ _ _ _ _ _ q2130 rfl rfl rfl false false q2145
                                               have q2147 := Oom.FM.Forward.lift2 _ _ _ q2126 q2146 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q788 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
                                                 (@Eq.refl ℤ (Int.negSucc 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl))
                                               have q2148 := Oom.fuse_cancel _ _ _ _ _ _ q74 (Oom.L (2 * width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q2149 := Oom.fuse_both _ _ _ _ _ _ q2148 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                               have q2150 := Oom.fuse_pos _ _ _ _ _ _ q2149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2147)
                                               have q2151 := Oom.fuse_left _ _ _ _ _ _ q68 (Oom.L (2 * width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2152 := Oom.fuse_cancel _ _ _ _ _ _ q2151 (Oom.L (0 + 0 + 2 * width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2153 := Oom.fuse_both _ _ _ _ _ _ q2152 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q2154 := Oom.fuse_neg _ _ _ _ _ _ q2153 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2150
                                               have q2155 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 2 * width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L
                                                 (2 * width Bool)) Oom.dotZ)))) _ _ (And.right (And.right q2121)) q2154 (@Oom.FM.Forward.constImp _ _ q2086)
                                               let q2157 := q2053 + (0 + 0 + 2 * width Bool)
                                               let q2158 := Oom.L q2157
                                               let q2159 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2158 q936)
                                               have q2171 := Oom.fuse_left _ _ _ _ _ _ q1590 q2054 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2172 := Oom.fuse_cancel _ _ _ _ _ _ q2171 q2158 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2173 := Oom.fuse_both _ _ _ _ _ _ q2172 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                                               have q2175 := Oom.fuse_left _ _ _ _ _ _ q1590 (Oom.L (0 + 0 + 2 * width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2176 := Oom.fuse_cancel _ _ _ _ _ _ q2175 q2158 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2177 := Oom.fuse_both _ _ _ _ _ _ q2176 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                                               have q2180 := fun (q2156 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true q2107 → Oom.Miss true q2159 → Oom.Miss true q1188 → False) (q2160 : Oom.Miss false
                                                 (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2158 (Oom.dot (Int.ofNat 1) q2054 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2158
                                                 (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0 + 2 * width Bool)) Oom.dotZ))) → False) (q2161 : Oom.Miss true q633) (q2162 : Oom.Miss true q516) (q2163 : Oom.Miss true q847)
                                                 (q2164 : Oom.Miss true q2107) (q2165 : Oom.Miss true q1188) (q2166 : Oom.Miss true q2057) (q2167 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                                                 (0 + 0 + 2 * width Bool)) q936))) => have q2169 := (fun (q2168 : Oom.Miss true q2159) => q2156 q2161 q2162 q2163 q2164 q2168 q2165 :); have q2179 := (fun (q2170 : Oom.Holds true q2159) =>
                                                 have q2174 := (Oom.fuse_pos _ _ _ _ _ _ q2173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2166 q2170 :); have q2178 := (Oom.fuse_pos _ _ _ _ _ _ q2177
                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2167 q2170 :); (q2160 q2174 q2178 :) :); (Oom.pivot _ _ q2169 q2179 :)
                                               let q2182 := q2157 + 1
                                               let q2183 := Oom.L q2182
                                               let q2184 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2183 q936)
                                               have q2195 := Oom.fuse_left _ _ _ _ _ _ q1590 q2158 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2196 := Oom.fuse_cancel _ _ _ _ _ _ q2195 q2183 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2197 := Oom.fuse_both _ _ _ _ _ _ q2196 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                                               have q2201 := fun (q2181 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true q2107 → Oom.Miss true q2184 → False) (q2185 : Oom.Miss false (Oom.dot
                                                 (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2183 (Oom.dot (Int.ofNat 1) q2158 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2183 (Oom.dot
                                                 (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q2186 : Oom.Miss true q633) (q2187 : Oom.Miss true q516) (q2188 : Oom.Miss true q847) (q2189 : Oom.Miss true q2107) (q2190 : Oom.Miss true q2159)
                                                 (q2191 : Oom.Miss true q1188) => have q2193 := (fun (q2192 : Oom.Miss true q2184) => q2181 q2186 q2187 q2188 q2189 q2192 :); have q2200 := (fun (q2194 : Oom.Holds true q2184) =>
                                                 have q2198 := (Oom.fuse_pos _ _ _ _ _ _ q2197 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2190 q2194 :); (q2185 q2198 (@Oom.fuse_pos _ _ _ _ q2184 q1188
                                                 (@Oom.fuse_both _ _ _ _ _ q937 (@Oom.fuse_cancel _ _ _ _ q936 q937 q1904 q2183 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) _ _ q2191 q2194) :) :); (Oom.pivot _ _ q2193 q2200 :)
                                               let q2203 := q11 * q2182
                                               let q2204 := Oom.L q2203
                                               let q2205 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2204 q846)
                                               have q2215 := Oom.fuse_left _ _ _ _ _ _ q1589 q933 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2216 := Oom.fuse_left _ _ _ _ _ _ q2215 q2183 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2217 := Oom.fuse_cancel _ _ _ _ _ _ q2216 q2204 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2218 := Oom.fuse_both _ _ _ _ _ _ q2217 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                               have q2222 := fun (q2202 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true q2205 → Oom.Miss true q2107 → False) (q2206 : Oom.Miss false (Oom.dot
                                                 (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2204 (Oom.dot (Int.ofNat 1) q2183 (Oom.dot (Int.ofNat 1) q933 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                 (Int.negSucc 0) q2204 Oom.dotZ)) → False) (q2207 : Oom.Miss true q633) (q2208 : Oom.Miss true q516) (q2209 : Oom.Miss true q847) (q2210 : Oom.Miss true q2107) (q2211 : Oom.Miss true q2184) =>
                                                 have q2213 := (fun (q2212 : Oom.Miss true q2205) => q2202 q2207 q2208 q2209 q2212 q2210 :); have q2221 := (fun (q2214 : Oom.Holds true q2205) =>
                                                 have q2219 := (Oom.fuse_pos _ _ _ _ _ _ q2218 rfl rfl rfl false _ q2211 q2214 :); (q2206 q2219 (@Oom.fuse_pos _ _ _ _ q2205 q847 (@Oom.fuse_both _ _ _ _ _ q846
                                                 (@Oom.fuse_cancel _ _ _ _ q846 q846 q1589 q2204 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) _ _ q2209 q2214) :) :); (Oom.pivot _ _ q2213 q2221 :)
                                               let q2224 := q2203 + q11
                                               let q2225 := Oom.L q2224
                                               let q2226 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2225 q846)
                                               have q2236 := Oom.fuse_left _ _ _ _ _ _ q1589 q2204 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2237 := Oom.fuse_cancel _ _ _ _ _ _ q2236 q2225 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2238 := Oom.fuse_both _ _ _ _ _ _ q2237 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                               have q2242 := fun (q2223 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q847 → Oom.Miss true q2226 → False) (q2227 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                 (Int.negSucc 0) q2225 (Oom.dot (Int.ofNat 1) q2204 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2225 (Oom.dot (Int.ofNat 1) q933 Oom.dotZ))) → False)
                                                 (q2228 : Oom.Miss true q633) (q2229 : Oom.Miss true q516) (q2230 : Oom.Miss true q847) (q2231 : Oom.Miss true q2205) (q2232 : Oom.Miss true q2107) => have q2234 := (fun
                                                 (q2233 : Oom.Miss true q2226) => q2223 q2228 q2229 q2230 q2233 :); have q2241 := (fun (q2235 : Oom.Holds true q2226) => have q2239 := (Oom.fuse_pos _ _ _ _ _ _ q2238 (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2231 q2235 :); (q2227 q2239 (@Oom.fuse_pos _ _ _ _ q2226 q2107 (@Oom.fuse_both _ _ _ _ _ q936
                                                 (@Oom.fuse_cancel _ _ _ _ q846 q936 q2215 q2225 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) _ _ q2232 q2235) :) :); (Oom.pivot _ _ q2234 q2241 :)
                                               let q2244 := Nat.card (Fin f.b) * q2224
                                               let q2245 := Oom.L q2244
                                               let q2246 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2245 q632)
                                               have q2255 := Oom.fuse_left _ _ _ _ _ _ q1588 q843 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2256 := Oom.fuse_left _ _ _ _ _ _ q2255 q2225 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2257 := Oom.fuse_cancel _ _ _ _ _ _ q2256 q2245 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2258 := Oom.fuse_both _ _ _ _ _ _ q2257 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                               have q2262 := fun (q2243 : Oom.Miss true q633 → Oom.Miss true q516 → Oom.Miss true q2246 → Oom.Miss true q847 → False) (q2247 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                 (Int.negSucc 0) q2245 (Oom.dot (Int.ofNat 1) q2225 (Oom.dot (Int.ofNat 1) q843 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                 (Int.negSucc 0) q2245 Oom.dotZ)) → False) (q2248 : Oom.Miss true q633) (q2249 : Oom.Miss true q516) (q2250 : Oom.Miss true q847) (q2251 : Oom.Miss true q2226) => have q2253 := (fun
                                                 (q2252 : Oom.Miss true q2246) => q2243 q2248 q2249 q2252 q2250 :); have q2261 := (fun (q2254 : Oom.Holds true q2246) =>
                                                 have q2259 := (Oom.fuse_pos _ _ _ _ _ _ q2258 rfl rfl rfl false _ q2251 q2254 :); (q2247 q2259 (@Oom.fuse_pos _ _ _ _ q2246 q633 (@Oom.fuse_both _ _ _ _ _ q632
                                                 (@Oom.fuse_cancel _ _ _ _ q632 q632 q1588 q2245 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) _ _ q2248 q2254) :) :); (Oom.pivot _ _ q2253 q2261 :)
                                               let q2264 := q2244 + Nat.card (Fin f.b)
                                               let q2265 := Oom.L q2264
                                               let q2266 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q2265 q632)
                                               have q2275 := Oom.fuse_left _ _ _ _ _ _ q1588 q2245 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2276 := Oom.fuse_cancel _ _ _ _ _ _ q2275 q2265 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2277 := Oom.fuse_both _ _ _ _ _ _ q2276 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                               have q2281 := fun (q2263 : Oom.Miss true q633 → Oom.Miss true q2266 → Oom.Miss true q516 → False) (q2267 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2265 (Oom.dot
                                                 (Int.ofNat 1) q2245 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2265 (Oom.dot (Int.ofNat 1) q843 Oom.dotZ))) → False) (q2268 : Oom.Miss true q633)
                                                 (q2269 : Oom.Miss true q516) (q2270 : Oom.Miss true q2246) (q2271 : Oom.Miss true q847) => have q2273 := (fun (q2272 : Oom.Miss true q2266) => q2263 q2268 q2272 q2269 :); have q2280 := (fun
                                                 (q2274 : Oom.Holds true q2266) => have q2278 := (Oom.fuse_pos _ _ _ _ _ _ q2277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2270 q2274 :); (q2267 q2278
                                                 (@Oom.fuse_pos _ _ _ _ q2266 q847 (@Oom.fuse_both _ _ _ _ _ q846 (@Oom.fuse_cancel _ _ _ _ q632 q846 q2255 q2265 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2)))
                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2271 q2274) :) :); (Oom.pivot _ _ q2273 q2280 :)
                                               let q2283 := peak fun (i : Fin q5 × q4.Site × q4.Site) =>
                                                 (tally fun (i_1 : Fin f.b) => (tally fun (i_2 : Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat
                                                                                  (nat_lit 16) * max (span fun (s : (Fin q5 → Fin f.b → Key ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k)
                                                                                  (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool)) => i_2.val) (span fun
                                                                                  (s : (Fin q5 → Fin f.b → Key ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k)
                                                                                  (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool)) => ((s.1 i.1 i_1).width
                                                                                  (Base.move g.toBase i)).val) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool) + OfNat.ofNat
                                                                                  (nat_lit 1)) + q11) + Nat.card (Fin f.b)
                                               let q2284 := Oom.L q2283
                                               let q2285 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2284 (Oom.dot (Int.ofNat 1) q2265 Oom.dotZ))
                                               have q2293 := Oom.fuse_right _ _ _ _ _ _ q1217 q2265 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2294 := Oom.fuse_cancel _ _ _ _ _ _ q2293 q2284 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q2295 := Oom.fuse_both _ _ _ _ _ _ q2294 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q2298 := fun (q2282 : Oom.Miss false q2285 → False) (q2286 : Oom.Miss true q633 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                 (Int.ofNat 1) q2284 q632)) → Oom.Miss true q516 → False) (q2287 : Oom.Miss true q633) (q2288 : Oom.Miss true q2266) (q2289 : Oom.Miss true q516) => have q2291 := (fun
                                                 (q2290 : Oom.Miss false q2285) => q2282 q2290 :); have q2297 := (fun (q2292 : Oom.Holds false q2285) => have q2296 := (Oom.fuse_pos _ _ _ _ _ _ q2295 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) true _ q2288 q2292 :); (q2286 q2287 q2296 q2289 :) :); (Oom.pivot _ _ q2291 q2297 :)
                                               have q2330 := fun (q2299 : Fin q5 × q4.Site × q4.Site) => have q2324 := (fun (q2300 : Fin f.b) => have q2311 := (fun (q2308 : (Fin q5 → Fin f.b → Key
                                                 ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin
                                                 (spool f) → Bool)) => have q2309 := (@Oom.fin_lt q10 ((q2308.1 q2299.1 q2300).width (Base.move g.toBase q2299)) :); (Nat.le_trans (Nat.le_of_lt q2309) (Nat.le_refl q10) :) :);
                                                 have q2312 := (Oom.Push.add _ _ _ _ (peak_le q2311) (Nat.le_refl 1) :); have q2313 := (@Eq.refl ℕ (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s : (Fin q5 → Fin f.b → Key
                                                 ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin
                                                 (spool f) → Bool)) => ((s.1 q2299.1 q2300).width (Base.move g.toBase q2299)).val) + OfNat.ofNat (nat_lit 1))) :); have q2314 := (Oom.eq_le (span fun (s : (Fin q5 → Fin f.b → Key
                                                 ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin
                                                 (spool f) → Bool)) => ((s.1 q2299.1 q2300).width (Base.move g.toBase q2299)).val) _ q2313 :); have q2318 := (fun (q2301 : Fin (spool f)) => have q2303 := (Nat.le_trans (Nat.le_of_lt
                                                 (@Oom.fin_lt (spool f) q2301)) (Nat.le_refl (spool f)) :); have q2304 := (fun (q2302 : (Fin q5 → Fin f.b → Key ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k)
                                                 (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool)) => q2303 :); have q2305 := (Oom.Push.add _ _ _ _
                                                 (peak_le q2304) (Nat.le_refl 1) :); have q2306 := (@Eq.refl ℕ (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s : (Fin q5 → Fin f.b → Key
                                                 ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin
                                                 (spool f) → Bool)) => q2301.val) + OfNat.ofNat (nat_lit 1))) :); have q2307 := (Oom.eq_le (span fun (s : (Fin q5 → Fin f.b → Key
                                                 ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin
                                                 (spool f) → Bool)) => q2301.val) _ q2306 :); have q2315 := (Oom.Push.maxi _ _ _ _ (Nat.le_trans q2307 (Oom.Push.cLog _ _ q2305)) (Nat.le_trans q2314 (Oom.Push.cLog _ _ q2312)) :);
                                                 have q2316 := (Oom.Push.add _ _ _ _ (Nat.le_refl (0 + (0 + 0 + 0))) (Oom.Push.mul _ _ _ _ (Nat.le_refl 16) q2315) :); have q2317 := (Oom.Push.add _ _ _ _ q2316 (Nat.le_refl
                                                 (0 + 0 + 2 * width Bool)) :); (Oom.Push.add _ _ _ _ q2317 (Nat.le_refl 1) :) :); have q2319 := (Oom.Push.mul _ _ _ _ (Nat.le_refl q11) (peak_le q2318) :); have q2320 := (@Oom.sum_bound (Fin
                                                 (spool f)) (Fintype.ofFinite (Fin (spool f))) (fun (i : Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat
                                                 (nat_lit 16) * max (span fun (s : (Fin q5 → Fin f.b → Key ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k)
                                                 (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool)) => i.val) (span fun (s : (Fin q5 → Fin f.b → Key
                                                 ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin
                                                 (spool f) → Bool)) => ((s.1 q2299.1 q2300).width (Base.move g.toBase q2299)).val) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool) + OfNat.ofNat
                                                 (nat_lit 1)) :); have q2321 := (@Eq.refl ℕ (@Finset.sum (Fin (spool f)) ℕ _ (@Finset.univ (Fin (spool f)) (Fintype.ofFinite (Fin (spool f)))) (fun (i : Fin (spool f)) => OfNat.ofNat
                                                 (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Fin q5 → Fin f.b → Key
                                                 ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin
                                                 (spool f) → Bool)) => i.val) (span fun (s : (Fin q5 → Fin f.b → Key ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k)
                                                 (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool)) => ((s.1 q2299.1 q2300).width
                                                 (Base.move g.toBase q2299)).val) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool) + OfNat.ofNat (nat_lit 1))) :); have q2322 := (Oom.eq_le (tally
                                                 fun (i : Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun
                                                 (s : (Fin q5 → Fin f.b → Key ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k)
                                                 (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool)) => i.val) (span fun (s : (Fin q5 → Fin f.b → Key
                                                 ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin
                                                 (spool f) → Bool)) => ((s.1 q2299.1 q2300).width (Base.move g.toBase q2299)).val) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool) + OfNat.ofNat
                                                 (nat_lit 1)) _ q2321 :); (Oom.Push.add _ _ _ _ (Nat.le_trans q2322 (Nat.le_trans q2320 q2319)) (Nat.le_refl q11) :) :); have q2325 := (Oom.Push.mul _ _ _ _ (Nat.le_refl (Nat.card (Fin f.b)))
                                                 (peak_le q2324) :); have q2326 := (@Oom.sum_bound (Fin f.b) (Fintype.ofFinite (Fin f.b)) (fun (i : Fin f.b) => (tally fun (i_1 : Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat
                                                 (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Fin q5 → Fin f.b → Key
                                                 ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin
                                                 (spool f) → Bool)) => i_1.val) (span fun (s : (Fin q5 → Fin f.b → Key ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k)
                                                 (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool)) => ((s.1 q2299.1 i).width
                                                 (Base.move g.toBase q2299)).val) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool) + OfNat.ofNat (nat_lit 1)) + q11) :); have q2327 := (@Eq.refl ℕ
                                                 (@Finset.sum (Fin f.b) ℕ _ (@Finset.univ (Fin f.b) (Fintype.ofFinite (Fin f.b))) (fun (i : Fin f.b) => (tally fun (i_1 : Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat
                                                 (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Fin q5 → Fin f.b → Key
                                                 ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin
                                                 (spool f) → Bool)) => i_1.val) (span fun (s : (Fin q5 → Fin f.b → Key ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k)
                                                 (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool)) => ((s.1 q2299.1 i).width
                                                 (Base.move g.toBase q2299)).val) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool) + OfNat.ofNat (nat_lit 1)) + q11)) :); have q2328 := (Oom.eq_le
                                                 (tally fun (i : Fin f.b) => (tally fun (i_1 : Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat
                                                 (nat_lit 16) * max (span fun (s : (Fin q5 → Fin f.b → Key ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k)
                                                 (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool)) => i_1.val) (span fun (s : (Fin q5 → Fin f.b → Key
                                                 ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin
                                                 (spool f) → Bool)) => ((s.1 q2299.1 i).width (Base.move g.toBase q2299)).val) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool) + OfNat.ofNat
                                                 (nat_lit 1)) + q11) _ q2327 :); (Oom.Push.add _ _ _ _ (Nat.le_trans q2328 (Nat.le_trans q2326 q2325)) (Nat.le_refl (Nat.card (Fin f.b))) :)
                                               let q2332 := Oom.L (q13 * q2283)
                                               let q2333 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q2332 q515)
                                               have q2341 := Oom.fuse_left _ _ _ _ _ _ q1587 q629 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2342 := Oom.fuse_left _ _ _ _ _ _ q2341 q2284 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2343 := Oom.fuse_cancel _ _ _ _ _ _ q2342 q2332 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2344 := Oom.fuse_both _ _ _ _ _ _ q2343 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q2348 := fun (q2331 : Oom.Miss true q2333 → Oom.Miss true q633 → False) (q2334 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2332 (Oom.dot (Int.ofNat 1) q2284
                                                 (Oom.dot (Int.ofNat 1) q629 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2332 Oom.dotZ)) → False) (q2335 : Oom.Miss true q633)
                                                 (q2336 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q2284 q632))) (q2337 : Oom.Miss true q516) => have q2339 := (fun (q2338 : Oom.Miss true q2333) =>
                                                 q2331 q2338 q2335 :); have q2347 := (fun (q2340 : Oom.Holds true q2333) => have q2345 := (Oom.fuse_pos _ _ _ _ _ _ q2344 rfl rfl rfl false _ q2336 q2340 :); (q2334 q2345
                                                 (@Oom.fuse_pos _ _ _ _ q2333 q516 (@Oom.fuse_both _ _ _ _ _ q515 (@Oom.fuse_cancel _ _ _ _ q515 q515 q1587 q2332 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
                                                 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2337 q2340) :) :); (Oom.pivot _ _ q2339 q2347 :)
                                               let q2350 := Oom.L q12
                                               let q2351 := Oom.dot (Int.ofNat 1) q2332 Oom.dotZ
                                               let q2352 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2350 q2351)
                                               have q2359 := Oom.fuse_right _ _ _ _ _ _ q1209 q2332 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2360 := Oom.fuse_cancel _ _ _ _ _ _ q2359 q2350 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q2361 := Oom.fuse_both _ _ _ _ _ _ q2360 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q2364 := fun (q2349 : Oom.Miss false q2352 → False) (q2353 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q2350 q515)) → Oom.Miss true q633 → False)
                                                 (q2354 : Oom.Miss true q2333) (q2355 : Oom.Miss true q633) => have q2357 := (fun (q2356 : Oom.Miss false q2352) => q2349 q2356 :); have q2363 := (fun (q2358 : Oom.Holds false q2352) =>
                                                 have q2362 := (Oom.fuse_pos _ _ _ _ _ _ q2361 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2354 q2358 :); (q2353 q2362 q2355 :) :); (Oom.pivot _ _ q2357 q2363 :)
                                               have q2365 := Oom.fuse_right _ _ _ _ _ _ q68 q2332 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               let q2366 := @Oom.L (@Finset.sum (Fin q5 × q4.Site × q4.Site) ℕ _ (@Finset.univ (Fin q5 × q4.Site × q4.Site) (Fintype.ofFinite (Fin q5 × q4.Site × q4.Site))) (fun
                                                 (i : Fin q5 × q4.Site × q4.Site) => (tally fun (i_1 : Fin f.b) => (tally fun (i_2 : Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat
                                                 (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Fin q5 → Fin f.b → Key ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k)
                                                 (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool)) => i_2.val) (span fun (s : (Fin q5 → Fin f.b → Key
                                                 ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin
                                                 (spool f) → Bool)) => ((s.1 i.1 i_1).width (Base.move g.toBase i)).val) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool) + OfNat.ofNat
                                                 (nat_lit 1)) + q11) + Nat.card (Fin f.b)))
                                               have q2367 := Oom.fuse_left _ _ _ _ _ _ q2365 q2366 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2368 := Oom.fuse_cancel _ _ _ _ _ _ q2367 q2350 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2369 := Oom.fuse_both _ _ _ _ _ _ q2368 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2370 := Oom.fuse_cancel _ _ _ _ _ _ q74 q2332 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2371 := Oom.fuse_cancel _ _ _ _ _ _ q2370 q2366 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q2372 := Oom.fuse_both _ _ _ _ _ _ q2371 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2373 := @Oom.sum_bound (Fin q5 × q4.Site × q4.Site) (Fintype.ofFinite (Fin q5 × q4.Site × q4.Site)) (fun (i : Fin q5 × q4.Site × q4.Site) => (tally fun (i_1 : Fin f.b) => (tally fun
                                                 (i_2 : Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun
                                                 (s : (Fin q5 → Fin f.b → Key ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k)
                                                 (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool)) => i_2.val) (span fun (s : (Fin q5 → Fin f.b → Key
                                                 ((Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin q5 × q4.Site × q4.Site ⊕ Bool × Fin q4.m × q4.Site) ⊕ Bool × Fin c.k → Bool → Fin
                                                 (spool f) → Bool)) => ((s.1 i.1 i_1).width (Base.move g.toBase i)).val) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width Bool) + OfNat.ofNat
                                                 (nat_lit 1)) + q11) + Nat.card (Fin f.b))
                                               have q2374 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2366 q2351)) (Oom.Laws.L_leRow _ _ q2373)
                                               have q2375 := Oom.fuse_pos _ _ _ _ _ _ q2372 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2374
                                               have q2376 := Oom.fuse_neg _ _ _ _ _ _ q2369 rfl rfl rfl false false q2375
                                               have q2377 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2350 (Oom.dot (Int.ofNat 1) q2366 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q12 _
                                                 (@Oom.eq_le q12 _ rfl)) q2376
                                               let q2379 := Oom.L q14
                                               let q2380 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2379 q515)
                                               have q2386 := Oom.fuse_left _ _ _ _ _ _ q1587 q2350 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2387 := Oom.fuse_cancel _ _ _ _ _ _ q2386 q2379 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2388 := Oom.fuse_both _ _ _ _ _ _ q2387 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q2393 := fun (q2378 : Oom.Miss true q2380 → False) (q2381 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2379 (Oom.dot
                                                 (Int.ofNat 1) q2350 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2379 (Oom.dot (Int.ofNat 1) q629 Oom.dotZ))) → False) (q2382 : Oom.Miss true
                                                 (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q2350 q515))) (q2383 : Oom.Miss true q633) => have q2391 := (fun (q2385 : Oom.Holds true q2380) =>
                                                 have q2389 := (Oom.fuse_pos _ _ _ _ _ _ q2388 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2382 q2385 :); (q2381 q2389 (@Oom.fuse_pos _ _ _ _ q2380 q633
                                                 (@Oom.fuse_both _ _ _ _ _ q632 (@Oom.fuse_cancel _ _ _ _ q515 q632 q2341 q2379 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                 (@Eq.refl Bool true) _ _ q2383 q2385) :) :); (Oom.pivot _ _ (fun (q2384 : Oom.Miss true q2380) => q2378 q2384) q2391 :)
                                               let q2395 := Oom.L q3
                                               have q2398 := Oom.fuse_right _ _ _ _ _ _ q68 q193 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                               have q2399 := Oom.fuse_right _ _ _ _ _ _ q2398 q294 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2400 := Oom.fuse_right _ _ _ _ _ _ q2399 q321 (Int.negSucc 103) (Int.ofNat 104) rfl
                                               have q2401 := Oom.fuse_right _ _ _ _ _ _ q2400 q510 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q2402 := Oom.fuse_left _ _ _ _ _ _ q2401 q2395 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2403 := Oom.fuse_cancel _ _ _ _ _ _ q2402 q2379 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2404 := Oom.fuse_both _ _ _ _ _ _ q2403 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q2405 := Oom.fuse_cancel _ _ _ _ _ _ q74 q193 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                               have q2406 := Oom.fuse_cancel _ _ _ _ _ _ q2405 q294 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q2407 := Oom.fuse_cancel _ _ _ _ _ _ q2406 q321 (Int.ofNat 104) (Int.negSucc 103) rfl
                                               have q2408 := Oom.fuse_cancel _ _ _ _ _ _ q2407 q510 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2409 := Oom.fuse_cancel _ _ _ _ _ _ q2408 q2395 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2410 := Oom.fuse_both _ _ _ _ _ _ q2409 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               let q2412 := Oom.L q2
                                               let q2413 := Oom.L (Focus.hop f)
                                               have q2417 := fun (q2411 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2395 (Oom.dot (Int.negSucc 0) q2412 (Oom.dot (Int.negSucc 0) q2413 Oom.dotZ)))))
                                                 (q2414 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2413 Oom.dotZ))) (q2415 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                 (Int.negSucc 0) q2412 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2395 _ _ _ (@Oom.Order.step _ _ q2413 q2412 _ _ rfl) rfl) q2411) q2414 q2415
                                               have q2418 := Oom.fuse_left _ _ _ _ _ _ q2401 q2413 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2419 := Oom.fuse_left _ _ _ _ _ _ q2418 q2412 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q2420 := Oom.fuse_cancel _ _ _ _ _ _ q2419 q2395 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2421 := Oom.fuse_both _ _ _ _ _ _ q2420 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2422 := Oom.fuse_left _ _ _ _ _ _ q2405 q294 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2423 := Oom.fuse_left _ _ _ _ _ _ q2422 q321 (Int.ofNat 104) (Int.ofNat 104) rfl
                                               have q2424 := Oom.fuse_left _ _ _ _ _ _ q2423 q510 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q2425 := Oom.fuse_left _ _ _ _ _ _ q2424 q2413 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q2426 := Oom.fuse_cancel _ _ _ _ _ _ q2425 q2412 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2427 := Oom.fuse_both _ _ _ _ _ _ q2426 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q2428 := Oom.fuse_cancel _ _ _ _ _ _ q74 q294 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q2429 := Oom.fuse_cancel _ _ _ _ _ _ q2428 q321 (Int.ofNat 104) (Int.negSucc 103) rfl
                                               have q2430 := Oom.fuse_cancel _ _ _ _ _ _ q2429 q510 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2431 := Oom.fuse_cancel _ _ _ _ _ _ q2430 q2413 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2432 := Oom.fuse_both _ _ _ _ _ _ q2431 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               let q2434 := Oom.L (f.b * f.w)
                                               have q2435 := Oom.eq_le _ (Focus.hop f) (@Eq.refl ℕ (f.b * f.w))
                                               have q2437 := fun (q2433 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2413 (Oom.dot (Int.negSucc 0) q2434 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q2435
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q2434 q2413 _ _ rfl) q2433)
                                               have q2438 := Oom.fuse_right _ _ _ _ _ _ q68 q294 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2439 := Oom.fuse_right _ _ _ _ _ _ q2438 q321 (Int.negSucc 103) (Int.ofNat 104) rfl
                                               have q2440 := Oom.fuse_right _ _ _ _ _ _ q2439 q510 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q2441 := Oom.fuse_left _ _ _ _ _ _ q2440 q2434 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q2442 := Oom.fuse_cancel _ _ _ _ _ _ q2441 q2413 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2443 := Oom.fuse_both _ _ _ _ _ _ q2442 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q2448 := fun (q2444 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2434 (Oom.dot (Int.negSucc 0) q1017 (Oom.dot (Int.negSucc 0) q903 Oom.dotZ)))))
                                                 (q2445 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q903 Oom.dotZ))) (q2446 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                 (Int.negSucc 0) q1017 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2434 _ _ _ (@Oom.Order.step _ _ q903 q1017 _ _ rfl) rfl) q2444) q2445 q2446
                                               have q2449 := Oom.fuse_left _ _ _ _ _ _ q2439 q903 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2450 := Oom.fuse_right _ _ _ _ _ _ q2449 q510 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                               have q2451 := Oom.fuse_left _ _ _ _ _ _ q2450 q1017 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q2452 := Oom.fuse_cancel _ _ _ _ _ _ q2451 q2434 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2453 := Oom.fuse_both _ _ _ _ _ _ q2452 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q2454 := Oom.fuse_cancel _ _ _ _ _ _ q390 q321 (Int.ofNat 104) (Int.negSucc 103) rfl
                                               have q2455 := Oom.fuse_left _ _ _ _ _ _ q2454 q903 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2456 := Oom.fuse_cancel _ _ _ _ _ _ q2455 q510 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2457 := Oom.fuse_cancel _ _ _ _ _ _ q2456 q1017 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2458 := Oom.fuse_both _ _ _ _ _ _ q2457 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q2461 := fun (q2459 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q903 (Oom.dot (Int.negSucc 0) q914 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                 (Oom.eq_bwd _ _ (@Focus.b_eq c f))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q914 q903 _ _ rfl) q2459)
                                               let q2463 := Oom.dot (Int.negSucc 0) q294 Oom.dotZ
                                               have q2464 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.binary c f))
                                               have q2466 := fun (q2462 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q459 q2463))) => Oom.Laws.V_le _ _ q2464 (@Oom.Order.restore _ _ _ _
                                                 (@Oom.Order.step _ _ q294 q459 _ q2463 rfl) q2462)
                                               have q2467 := Oom.fuse_cancel _ _ _ _ _ _ q2428 q459 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2468 := Oom.fuse_both _ _ _ _ _ _ q2467 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q2469 := Oom.fuse_pos _ _ _ _ _ _ q2468 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2466)
                                               have q2470 := Oom.fuse_left _ _ _ _ _ _ q2438 q459 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2471 := Oom.fuse_cancel _ _ _ _ _ _ q2470 q914 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2472 := Oom.fuse_both _ _ _ _ _ _ q2471 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2473 := Oom.fuse_neg _ _ _ _ _ _ q2472 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2469
                                               have q2474 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q914 (Oom.dot (Int.negSucc 0) q459 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                                 (2 ^ f.d))) q2473
                                               have q2475 := Oom.fuse_cancel _ _ _ _ _ _ q2428 q914 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2476 := Oom.fuse_both _ _ _ _ _ _ q2475 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q2477 := Oom.fuse_pos _ _ _ _ _ _ q2476 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2474)
                                               have q2478 := Oom.fuse_left _ _ _ _ _ _ q2438 q914 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2479 := Oom.fuse_cancel _ _ _ _ _ _ q2478 q903 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2480 := Oom.fuse_both _ _ _ _ _ _ q2479 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2481 := Oom.fuse_neg _ _ _ _ _ _ q2480 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2477
                                               have q2482 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2461 q2481)
                                               have q2483 := Oom.fuse_cancel _ _ _ _ _ _ q2428 q903 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2484 := Oom.fuse_both _ _ _ _ _ _ q2483 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q2485 := Oom.fuse_pos _ _ _ _ _ _ q2484 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2482
                                               have q2488 := fun (q2486 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1017 q1045))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.w_eq c f)))
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1038 q1017 _ q1045 rfl) q2486)
                                               have q2489 := Oom.fuse_right _ _ _ _ _ _ q68 q321 (Int.negSucc 103) (Int.ofNat 104) rfl
                                               have q2490 := Oom.fuse_right _ _ _ _ _ _ q2489 q510 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2491 := Oom.fuse_left _ _ _ _ _ _ q2490 q1038 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2492 := Oom.fuse_cancel _ _ _ _ _ _ q2491 q1017 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2493 := Oom.fuse_both _ _ _ _ _ _ q2492 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q2494 := Oom.fuse_cancel _ _ _ _ _ _ q74 q321 (Int.ofNat 104) (Int.negSucc 103) rfl
                                               have q2495 := Oom.fuse_cancel _ _ _ _ _ _ q2494 q510 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q2496 := Oom.fuse_cancel _ _ _ _ _ _ q2495 q1038 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2497 := Oom.fuse_both _ _ _ _ _ _ q2496 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2502 := fun (q2498 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1038 (Oom.dot (Int.negSucc 0) q1043 (Oom.dot (Int.negSucc 0) q576 Oom.dotZ)))))
                                                 (q2499 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q576 Oom.dotZ))) (q2500 : Oom.Miss false q1104) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1038 _ _ _ (@Oom.Order.step _ _ q576 q1043 _ _ rfl) rfl) q2498) q2499 q2500
                                               have q2503 := Oom.fuse_left _ _ _ _ _ _ q2490 q576 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2504 := Oom.fuse_left _ _ _ _ _ _ q2503 q1043 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q2505 := Oom.fuse_cancel _ _ _ _ _ _ q2504 q1038 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2506 := Oom.fuse_both _ _ _ _ _ _ q2505 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2507 := Oom.fuse_left _ _ _ _ _ _ q2494 q510 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2508 := Oom.fuse_left _ _ _ _ _ _ q2507 q576 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2509 := Oom.fuse_cancel _ _ _ _ _ _ q2508 q1043 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2510 := Oom.fuse_both _ _ _ _ _ _ q2509 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2513 := fun (q2511 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q576 (Oom.dot (Int.negSucc 0) q595 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q2464
                                                 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q595 q576 _ _ rfl) q2511)
                                               have q2514 := Oom.fuse_right _ _ _ _ _ _ q68 q510 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2515 := Oom.fuse_left _ _ _ _ _ _ q2514 q595 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2516 := Oom.fuse_cancel _ _ _ _ _ _ q2515 q576 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2517 := Oom.fuse_both _ _ _ _ _ _ q2516 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2518 := Oom.fuse_cancel _ _ _ _ _ _ q74 q510 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q2519 := Oom.fuse_cancel _ _ _ _ _ _ q2518 q595 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2520 := Oom.fuse_both _ _ _ _ _ _ q2519 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q2521 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q595 (Oom.dot (Int.negSucc 0) q510 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q293))
                                               have q2522 := Oom.fuse_pos _ _ _ _ _ _ q2520 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2521
                                               have q2523 := Oom.fuse_neg _ _ _ _ _ _ q2517 rfl rfl rfl false false q2522
                                               have q2524 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2513 q2523)
                                               have q2525 := Oom.fuse_cancel _ _ _ _ _ _ q2518 q576 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2526 := Oom.fuse_both _ _ _ _ _ _ q2525 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q2527 := Oom.fuse_pos _ _ _ _ _ _ q2526 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2524
                                               have q2528 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q1036) _ (shield_eq 104) (@Eq.refl Bool true)
                                               have q2529 := Oom.fuse_right _ _ _ _ _ _ q1057 q321 (Int.negSucc 103) (Int.ofNat 1) rfl
                                               have q2530 := Oom.fuse_left _ _ _ _ _ _ q2529 q547 (Int.negSucc 103) (Int.negSucc 0) rfl
                                               have q2531 := Oom.fuse_cancel _ _ _ _ _ _ q2530 q1043 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2532 := Oom.fuse_both _ _ _ _ _ _ q2531 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2533 := Oom.fuse_neg _ _ _ _ _ _ q2532 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ q548 _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q511 _ q569 q547 _ _ (@Eq.refl ℤ
                                                 (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ q548
                                                 (Oom.FM.Forward.lift1 _ _ q564 q574)))
                                               have q2534 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1043 (Oom.dot (Int.negSucc 103) q547 Oom.dotZ)))) _ q2528 q2533
                                               have q2535 := Oom.fuse_pos _ _ _ _ _ _ q2510 rfl rfl rfl true _ q2527 (Oom.FM.Forward.toHolds _ _ q2534)
                                               have q2536 := Oom.fuse_neg _ _ _ _ _ _ q2506 rfl rfl rfl false false q2535
                                               have q2537 := Oom.fuse_right _ _ _ _ _ _ q74 q510 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2538 := Oom.fuse_cancel _ _ _ _ _ _ q2537 q576 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2539 := Oom.fuse_both _ _ _ _ _ _ q2538 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q2540 := Oom.fuse_both _ _ _ _ _ _ q599 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q2541 := Oom.fuse_pos _ _ _ _ _ _ q2540 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1111
                                               have q2542 := Oom.fuse_pos _ _ _ _ _ _ q2539 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2541 q2524
                                               let q2543 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1038 (Oom.dot (Int.negSucc 0) q510 (Oom.dot (Int.negSucc 103) q321 Oom.dotZ)))
                                               have q2544 := Oom.FM.Forward.constImp (Oom.Miss false q2543) _ q2542
                                               have q2545 := Oom.fuse_pos _ _ _ _ _ _ q1094 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q755
                                               have q2546 := Oom.fuse_pos _ _ _ _ _ _ q1090 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2545 q757
                                               have q2547 := Oom.fuse_pos _ _ _ _ _ _ q1085 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2546 q1097
                                               have q2548 := Oom.fuse_pos _ _ _ _ _ _ q1081 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2547 q1099
                                               have q2549 := Oom.fuse_right _ _ _ _ _ _ q74 q321 (Int.negSucc 103) (Int.negSucc 103) rfl
                                               have q2550 := Oom.fuse_cancel _ _ _ _ _ _ q2549 q1043 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2551 := Oom.fuse_both _ _ _ _ _ _ q2550 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q2552 := Oom.fuse_pos _ _ _ _ _ _ q2551 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2548 (Oom.FM.Forward.toHolds _ _ q2534)
                                               have q2553 := Oom.FM.Forward.constImp (Oom.Miss false q2543) _ q2552
                                               have q2554 := Oom.FM.Forward.lift3 _ _ _ _ q2502 q2536 q2544 q2553
                                               have q2555 := Oom.fuse_pos _ _ _ _ _ _ q2497 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2554)
                                               have q2556 := Oom.fuse_neg _ _ _ _ _ _ q2493 rfl rfl rfl false false q2555
                                               have q2557 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2488 q2556)
                                               have q2558 := Oom.fuse_pos _ _ _ _ _ _ q2458 rfl rfl rfl true _ q2485 q2557
                                               have q2559 := Oom.fuse_neg _ _ _ _ _ _ q2453 rfl rfl rfl false false q2558
                                               have q2560 := Oom.fuse_right _ _ _ _ _ _ q74 q294 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2561 := Oom.fuse_cancel _ _ _ _ _ _ q2560 q903 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2562 := Oom.fuse_both _ _ _ _ _ _ q2561 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q2563 := Oom.fuse_both _ _ _ _ _ _ q908 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q2564 := Oom.fuse_pos _ _ _ _ _ _ q2563 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor q293))
                                               have q2565 := Oom.fuse_pos _ _ _ _ _ _ q2562 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2564 q2482
                                               let q2566 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2434 (Oom.dot (Int.negSucc 0) q510 (Oom.dot (Int.negSucc 103) q321 q2463)))
                                               have q2567 := Oom.FM.Forward.constImp (Oom.Miss false q2566) _ q2565
                                               have q2568 := Oom.fuse_right _ _ _ _ _ _ q2549 q510 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2569 := Oom.fuse_cancel _ _ _ _ _ _ q2568 q1017 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2570 := Oom.fuse_both _ _ _ _ _ _ q2569 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q2571 := Oom.fuse_pos _ _ _ _ _ _ q1110 rfl rfl rfl false _ q2548 q1111
                                               have q2572 := Oom.fuse_pos _ _ _ _ _ _ q2570 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2571 q2557
                                               have q2573 := Oom.FM.Forward.constImp (Oom.Miss false q2566) _ q2572
                                               have q2574 := Oom.FM.Forward.lift3 _ _ _ _ q2448 q2559 q2567 q2573
                                               have q2575 := Oom.fuse_cancel _ _ _ _ _ _ q2430 q2434 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2576 := Oom.fuse_both _ _ _ _ _ _ q2575 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2577 := Oom.fuse_pos _ _ _ _ _ _ q2576 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2574)
                                               have q2578 := Oom.fuse_neg _ _ _ _ _ _ q2443 rfl rfl rfl false false q2577
                                               have q2579 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2437 q2578)
                                               have q2580 := Oom.fuse_pos _ _ _ _ _ _ q2432 rfl rfl rfl true _ Oom.miss_zero q2579
                                               have q2581 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q2) _ (shield_eq 10000) (@Eq.refl Bool true)
                                               have q2582 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                                               have q2583 := Oom.fuse_right _ _ _ _ _ _ q2582 q193 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                               have q2584 := Oom.fuse_left _ _ _ _ _ _ q2583 q1321 (Int.negSucc 9999) (Int.negSucc 0) rfl
                                               have q2585 := Oom.fuse_cancel _ _ _ _ _ _ q2584 q2412 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2586 := Oom.fuse_both _ _ _ _ _ _ q2585 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q2589 := fun (q2587 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1321 (Oom.dot (Int.negSucc 0) q1333 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                 (Oom.eq_bwd _ _ (Scale.S_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1333 q1321 _ _ rfl) q2587)
                                               have q2590 := Oom.fuse_right _ _ _ _ _ _ q68 q193 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2591 := Oom.fuse_left _ _ _ _ _ _ q2590 q1333 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2592 := Oom.fuse_cancel _ _ _ _ _ _ q2591 q1321 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2593 := Oom.fuse_both _ _ _ _ _ _ q2592 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2594 := Oom.fuse_cancel _ _ _ _ _ _ q74 q193 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q2595 := Oom.fuse_cancel _ _ _ _ _ _ q2594 q1333 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2596 := Oom.fuse_both _ _ _ _ _ _ q2595 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q2597 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1333 (Oom.dot (Int.negSucc 0) q193 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dS)))
                                               have q2598 := Oom.fuse_pos _ _ _ _ _ _ q2596 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2597
                                               have q2599 := Oom.fuse_neg _ _ _ _ _ _ q2593 rfl rfl rfl false false q2598
                                               have q2600 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2589 q2599)
                                               have q2601 := Oom.fuse_cancel _ _ _ _ _ _ q2594 q1321 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2602 := Oom.fuse_both _ _ _ _ _ _ q2601 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q2603 := Oom.fuse_pos _ _ _ _ _ _ q2602 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2600
                                               have q2604 := Oom.fuse_neg _ _ _ _ _ _ q2586 rfl rfl rfl false false q2603
                                               have q2605 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2412 (Oom.dot (Int.negSucc 9999) q1321 Oom.dotZ)))) _ q2581 q2604
                                               have q2606 := Oom.fuse_pos _ _ _ _ _ _ q2427 rfl rfl rfl true _ q2580 (Oom.FM.Forward.toHolds _ _ q2605)
                                               have q2607 := Oom.fuse_neg _ _ _ _ _ _ q2421 rfl rfl rfl false false q2606
                                               have q2608 := Oom.fuse_right _ _ _ _ _ _ q2560 q321 (Int.negSucc 103) (Int.negSucc 103) rfl
                                               have q2609 := Oom.fuse_right _ _ _ _ _ _ q2608 q510 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2610 := Oom.fuse_cancel _ _ _ _ _ _ q2609 q2413 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2611 := Oom.fuse_both _ _ _ _ _ _ q2610 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q2612 := Oom.fuse_left _ _ _ _ _ _ q74 q294 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2613 := Oom.fuse_left _ _ _ _ _ _ q2612 q321 (Int.negSucc 103) (Int.negSucc 103) rfl
                                               have q2614 := Oom.fuse_cancel _ _ _ _ _ _ q2613 q510 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2615 := Oom.fuse_both _ _ _ _ _ _ q2614 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q2616 := Oom.fuse_left _ _ _ _ _ _ q74 q193 (Int.negSucc 103999999999999999999) (Int.negSucc 103999999999999999999) rfl
                                               have q2617 := Oom.fuse_cancel _ _ _ _ _ _ q2616 q294 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2618 := Oom.fuse_both _ _ _ _ _ _ q2617 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q2619 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor q293)
                                               have q2620 := Oom.fuse_pos _ _ _ _ _ _ q2618 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2547 q2619
                                               have q2621 := Oom.fuse_left _ _ _ _ _ _ q1079 q294 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2622 := Oom.fuse_cancel _ _ _ _ _ _ q2621 q321 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2623 := Oom.fuse_both _ _ _ _ _ _ q2622 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q2624 := Oom.fuse_pos _ _ _ _ _ _ q2623 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2620 q1099
                                               have q2625 := Oom.fuse_pos _ _ _ _ _ _ q2615 rfl rfl rfl false _ q2624 q1111
                                               have q2626 := Oom.fuse_pos _ _ _ _ _ _ q2611 rfl rfl rfl false _ q2625 q2579
                                               let q2627 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2395 q515)
                                               have q2628 := Oom.FM.Forward.constImp (Oom.Miss false q2627) _ q2626
                                               have q2629 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000) (Int.ofNat 1)
                                               have q2630 := Oom.fuse_right _ _ _ _ _ _ q2629 q16 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) rfl
                                               have q2631 := Oom.fuse_cancel _ _ _ _ _ _ q2630 q101 (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2632 := Oom.fuse_both _ _ _ _ _ _ q2631 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q2633 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000)
                                                 (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000001)
                                               have q2634 := Oom.fuse_cancel _ _ _ _ _ _ q2633 q16 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2635 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000)
                                               have q2636 := Oom.fuse_both _ _ _ _ _ _ q2634 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2635
                                               have q2637 := Oom.fuse_pos _ _ _ _ _ _ q2636 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q755
                                               have q2638 := Oom.fuse_pos _ _ _ _ _ _ q2632 rfl rfl rfl false _ q2637 q757
                                               have q2639 := Oom.fuse_right _ _ _ _ _ _ q235 q101 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999) rfl
                                               have q2640 := Oom.fuse_cancel _ _ _ _ _ _ q2639 q193 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                               have q2641 := Oom.fuse_both _ _ _ _ _ _ q2640 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                               have q2642 := Oom.fuse_pos _ _ _ _ _ _ q2641 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2638 q1097
                                               have q2643 := Oom.fuse_cancel _ _ _ _ _ _ q1584 q2412 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2644 := Oom.fuse_both _ _ _ _ _ _ q2643 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                               have q2645 := Oom.fuse_pos _ _ _ _ _ _ q2644 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2642 (Oom.FM.Forward.toHolds _ _ q2605)
                                               have q2646 := Oom.FM.Forward.constImp (Oom.Miss false q2627) _ q2645
                                               have q2647 := Oom.FM.Forward.lift3 _ _ _ _ q2417 q2607 q2628 q2646
                                               have q2648 := Oom.fuse_pos _ _ _ _ _ _ q2410 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2647)
                                               have q2649 := Oom.fuse_neg _ _ _ _ _ _ q2404 rfl rfl rfl true true q2648
                                               have q2650 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q14))
                                               have q2655 := fun (q2652 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2332 (Oom.dot (Int.ofNat 1) q2284 (Oom.dot (Int.ofNat 1) q629 Oom.dotZ)))))
                                                 (q2653 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2332 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q13 q2283 _ rfl) (@Oom.Order.restore _ _ _ _
                                                 (@Oom.Order.ins _ q2332 _ _ _ (@Oom.Order.step _ _ q629 q2284 _ _ rfl) rfl) q2652) q2653
                                               have q2658 := @And.left (Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q2265 (Oom.dot 1 q2245 Oom.dotZ))) → Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q2265
                                                 (Oom.dot 1 q843 Oom.dotZ))) → False) ((Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot (-1) q2265 (Oom.dot 1 q2245 Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU
                                                 (Oom.dot 1 q843 Oom.dotZ)) → False) ∧ (Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot (-1) q2265 (Oom.dot 1 q843 Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU
                                                 (Oom.dot 1 q2245 Oom.dotZ)) → False)) (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q2264))
                                               have q2662 := fun (q2659 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2245 (Oom.dot (Int.ofNat 1) q2225 (Oom.dot (Int.ofNat 1) q843 Oom.dotZ)))))
                                                 (q2660 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2245 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q2244)) (@Oom.Order.restore _ _ _ _
                                                 (@Oom.Order.ins _ q2245 _ _ _ (@Oom.Order.step _ _ q843 q2225 _ _ rfl) rfl) q2659) q2660
                                               have q2664 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q2224))
                                               have q2668 := fun (q2665 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2204 (Oom.dot (Int.ofNat 1) q2183 (Oom.dot (Int.ofNat 1) q933 Oom.dotZ)))))
                                                 (q2666 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2204 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q2203)) (@Oom.Order.restore _ _ _ _
                                                 (@Oom.Order.ins _ q2204 _ _ _ (@Oom.Order.step _ _ q933 q2183 _ _ rfl) rfl) q2665) q2666
                                               have q2670 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q2182))
                                               have q2676 := fun (q2673 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2029 (Oom.dot (Int.ofNat 1) q2007 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))))
                                                 (q2674 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2029 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q2028)) (@Oom.Order.restore _ _ _ _
                                                 (@Oom.Order.ins _ q2029 _ _ _ (@Oom.Order.step _ _ _ q2007 _ _ rfl) rfl) q2673) q2674
                                               have q2679 := @And.left (Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q1963 (Oom.dot 1 q1938 Oom.dotZ))) → Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q1963 (Oom.dot 1
                                                 (Oom.L 1) Oom.dotZ))) → False) ((Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot (-1) q1963 (Oom.dot 1 q1938 Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot 1
                                                 (Oom.L 1) Oom.dotZ)) → False) ∧ (Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot (-1) q1963 (Oom.dot 1 (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU
                                                 (Oom.dot 1 q1938 Oom.dotZ)) → False)) (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1962))
                                               have q2682 := @And.left (Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q1880 (Oom.dot 1 q1852 Oom.dotZ))) → Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q1880 (Oom.dot 1
                                                 (Oom.L 1) Oom.dotZ))) → False) ((Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot (-1) q1880 (Oom.dot 1 q1852 Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot 1
                                                 (Oom.L 1) Oom.dotZ)) → False) ∧ (Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot (-1) q1880 (Oom.dot 1 (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU
                                                 (Oom.dot 1 q1852 Oom.dotZ)) → False)) (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1879))
                                               have q2685 := @And.left (Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q1761 (Oom.dot 1 q1603 Oom.dotZ))) → Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q1761
                                                 (Oom.dot 1 q1642 Oom.dotZ))) → False) ((Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot (-1) q1761 (Oom.dot 1 q1603 Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU
                                                 (Oom.dot 1 q1642 Oom.dotZ)) → False) ∧ (Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot (-1) q1761 (Oom.dot 1 q1642 Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU
                                                 (Oom.dot 1 q1603 Oom.dotZ)) → False)) (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1760))
                                               have q2687 := @And.left (Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q1567 (Oom.dot 1 q1445 Oom.dotZ))) → Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q1567
                                                 (Oom.dot 1 q1473 Oom.dotZ))) → False) ((Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot (-1) q1567 (Oom.dot 1 q1445 Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU
                                                 (Oom.dot 1 q1473 Oom.dotZ)) → False) ∧ (Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot (-1) q1567 (Oom.dot 1 q1473 Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU
                                                 (Oom.dot 1 q1445 Oom.dotZ)) → False)) (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1566))
                                               have q2695 := Oom.fuse_cancel _ _ _ _ _ _ q723 q173 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2696 := Oom.fuse_both _ _ _ _ _ _ q2695 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2697 := Oom.fuse_neg _ _ _ _ _ _ q2696 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q722
                                               have q2698 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q173 q728))) _ (Oom.Laws.L_leRow _ _ (Scale.R0_upper c)) q2697
                                               have q2700 := Oom.fuse_right _ _ _ _ _ _ q68 q16 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               let q2701 := Oom.L (2 ^ c.M)
                                               have q2702 := Oom.fuse_left _ _ _ _ _ _ q2700 q2701 (Int.ofNat 1) (Int.ofNat 1) rfl
                                               have q2703 := Oom.fuse_cancel _ _ _ _ _ _ q2702 q80 (Int.negSucc 0) (Int.negSucc 0) rfl
                                               have q2704 := Oom.fuse_both _ _ _ _ _ _ q2703 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                               have q2705 := Oom.fuse_cancel _ _ _ _ _ _ q74 q16 (Int.negSucc 0) (Int.ofNat 1) rfl
                                               have q2706 := Oom.fuse_cancel _ _ _ _ _ _ q2705 q2701 (Int.ofNat 1) (Int.negSucc 0) rfl
                                               have q2707 := Oom.fuse_both _ _ _ _ _ _ q2706 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                               have q2708 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2701 (Oom.dot (Int.ofNat 1) q16 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M)))
                                               have q2709 := Oom.fuse_pos _ _ _ _ _ _ q2707 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2708
                                               have q2710 := Oom.fuse_neg _ _ _ _ _ _ q2704 rfl rfl rfl false false q2709
                                               have q2711 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q80 (Oom.dot (Int.ofNat 1) q2701 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                 (Scale.M_upper c)) q2710
                                               have q2713 := fun (q1 : Nat.lt q3 q14) => have q2397 := (fun (q2394 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2379 (Oom.dot (Int.negSucc 0) q2395 Oom.dotZ)))) =>
                                                 And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q2395 q2379 _ _ rfl) q2394) :); have q2651 := (Oom.combine _ _ _ q2393
                                                 (Oom.FM.Forward.lift1 _ _ q2397 q2649) q2650 :); have q2656 := (Oom.combine _ _ _ q2348 (Oom.combine _ _ _ q2364 q2377 q2651) q2655 :); have q2657 := (Oom.combine _ _ _ q2298
                                                 (Oom.Laws.L_leRow _ _ (peak_le q2330)) q2656 :); have q2663 := (Oom.combine _ _ _ q2262 (Oom.combine _ _ _ q2281 q2657 q2658) q2662 :); have q2669 := (Oom.combine _ _ _ q2222
                                                 (Oom.combine _ _ _ q2242 q2663 q2664) q2668 :); have q2671 := (Oom.combine _ _ _ q2180 (Oom.combine _ _ _ q2201 q2669 q2670) (And.left (@Oom.Laws.L_add_up q2053 _ q2157 rfl)) :);
                                                 have q2672 := (Oom.combine _ _ _ q2072 q2104 (Oom.combine _ _ _ q2120 q2155 q2671) :); have q2677 := (Oom.combine _ _ _ q2026 (Oom.combine _ _ _ q2051 q2672 q2676) (Oom.Laws.L_max_up _ _ _
                                                 (@Eq.refl ℕ q2006)) :); have q2678 := (Oom.combine _ _ _ q2004 (Oom.Laws.L_leRow _ _ (Oom.C.add q10 1)) q2677 :); have q2680 := (Oom.combine _ _ _ q1960 (Oom.combine _ _ _ q1983 q2678 q2679)
                                                 (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q1937)) :); have q2681 := (Oom.combine _ _ _ q1934 (Oom.Laws.L_leRow _ _ (Oom.C.add (spool f) 1)) q2680 :); have q2683 := (Oom.combine _ _ _ q1877
                                                 (Oom.combine _ _ _ q1910 q2681 q2682) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q1851)) :); have q2684 := (Oom.combine _ _ _ q1810 q1822 (Oom.combine _ _ _ q1839 q1848 q2683) :);
                                                 have q2686 := (Oom.combine _ _ _ q1671 q1758 (Oom.combine _ _ _ q1786 q2684 q2685) :); have q2688 := (Oom.combine _ _ _ q1601 (Oom.combine _ _ _ q1626 q1639 q2686) q2687 :);
                                                 have q2689 := (Oom.combine _ _ _ q1469 q1470 (Oom.combine _ _ _ q1502 q1564 q2688) :); have q2690 := (Oom.combine _ _ _ q1256 q1257 (Oom.combine _ _ _ q1289 q1443 q2689) :);
                                                 have q2691 := (Oom.combine _ _ _ q900 q931 (Oom.combine _ _ _ q999 q1184 q2690) :); have q2692 := (Oom.combine _ _ _ q626 q627 (Oom.combine _ _ _ q688 q841 q2691) :);
                                                 have q2693 := (Oom.combine _ _ _ q508 (Oom.FM.Forward.lift1 _ _ q341 q351) (Oom.combine _ _ _ q545 q606 q2692) :); have q2694 := (Oom.combine _ _ _ q253 (Oom.FM.Forward.lift1 _ _ q257 q291)
                                                 (Oom.combine _ _ _ q319 q478 q2693) :); have q2699 := (Oom.combine _ _ _ q157 (Oom.FM.Forward.lift1 _ _ q161 q171) (Oom.combine _ _ _ q191 q2694 q2698) :);
                                                 (Oom.combine _ _ _ q64 (Oom.FM.Forward.lift1 _ _ q67 q78) (Oom.combine _ _ _ q99 q2699 q2711) :)
                                               exact Nat.le_of_not_gt q2713)

lemma moves_frames (K : g.Keys f b) (Y : g.Rolls f) :
    g.movesOK f (g.chart f σ K) (g.paint f σ Y) = g.Frames f K Y := by
  apply propext
  rw [Frames, forall_comm]
  refine forall_congr' fun a => ?_
  rw [← (g.place f σ a.1).forall_congr_right]
  refine forall_congr' fun i => ?_
  simp only [chart_place, Tied]
  simp only [fun t => g.paint_at f σ Y i (g.move a) t a.1 rfl]

/-- For one kind t (adjacent links or closing), collect the
sending (respectively receiving) endpoints and mask to live widths. -/
def packets (t side : Bool) (C : g.Charts f b) (y : g.Rolls f) :
    g.Bundle f :=
  fun s =>
    (fun p => p.2.val < ((C (g.shift t p.1.1 side) s).width (g.link t p.1)).val,
     fun p => y s (g.link t p.1) side p.2)

def jump (t : Bool) : g.Row := bif t then Fin.last _ else g.level g.first true

/-- Permutation from receiving slot to sending slot. -/
def returnTag (t : Bool) := (g.place f σ (g.jump t)).symm

lemma step_return (t) (j : g.Rung) (i) :
    g.returnTag f σ t (g.place f σ (g.shift t j true) i) =
      g.place f σ (g.shift t j false) i := by
  unfold returnTag place
  have : (g.shift t j true).val = (g.jump t).val + (g.shift t j false).val := by
    cases t <;> simp [Base.shift, jump, Base.level, Base.first, add_comm]
  rw [this, pow_add, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]

section Packet
variable (t : Bool) (K : g.Keys f b) (Y : g.Rolls f)

/-- Packets still in slot coordinates, from back-end data
indexed by anchors. -/
def anchored (side : Bool) :=
  g.packets f t side (g.chart f σ K) (g.paint f σ Y)

lemma mask (a : g.Track) (w) (side : Bool) (i) :
    (g.anchored f σ t K Y side (g.place f σ (g.shift t a.1 side) i)).1 (a, w) =
      (w.val < ((K i).width (g.link t a)).val) := by
  simp [anchored, packets, chart_place]

lemma data_at (a : g.Track) (w) (side : Bool) (i) :
    (g.anchored f σ t K Y side (g.place f σ (g.shift t a.1 side) i)).2 (a, w) =
      Y i (g.link t a) side w :=
  congrFun (g.paint_at f σ Y i (g.link t a) side _ rfl) w

lemma masks_align (s) :
    (g.anchored f σ t K Y false (g.returnTag f σ t s)).1 =
    (g.anchored f σ t K Y true s).1 := by
  funext ⟨a, w⟩
  obtain ⟨i, rfl⟩ := (g.place f σ (g.shift t a.1 true)).surjective s
  rw [step_return, mask, mask]

lemma shipment :
    (∀ s, g.Agree f (g.anchored f σ t K Y false (g.returnTag f σ t s))
          (g.anchored f σ t K Y true s)) ↔ g.Links f K Y t := by
  unfold Agree Links
  conv => lhs; intro s; rw [Prod.forall]
  conv => lhs; rw [forall_comm]
  conv => rhs; rw [forall_comm]
  refine forall_congr' fun a => ?_
  rw [← (g.place f σ (g.shift t a.1 true)).forall_congr_right]
  simp only [step_return, mask, data_at]
  rfl

lemma mask_mass (side : Bool) :
    ∑ s, pop (g.anchored f σ t K Y side s).1 = ∑ i, g.traffic (K i) t := by
  simp only [pop_eq, traffic, Fintype.sum_prod_type (α₁ := g.Track)]
  conv => lhs; rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (g.place f σ (g.shift t a.1 side))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mask]
  have p := pop_fin _ _ (Nat.le_of_lt_succ ((K i).width (g.link t a)).isLt)
  rw [pop_eq] at p
  apply Eq.trans _ p
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl

end Packet

abbrev LinkTags := Bool → Slot f → Slot f
abbrev Receipts := Bool → Map f
abbrev Relay (c : Scale) := Bool × Mail.Index c

def tags : LinkTags f := fun t => g.returnTag f σ t

variable [PairAPI]

def relay (u : LinkTags f) (C : g.Charts f b) (y : g.Rolls f) (r : Receipts f) :
    Relay c → Query f.b f.w :=
  fun p => g.courier f (u p.1) (g.packets f p.1 false C y) (g.packets f p.1 true C y) (r p.1) p.2

set_option maxHeartbeats 4000000 in
lemma relay_gates :
    Gates (fun p : _ × g.Charts f b × _ × _ =>
      g.relay f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (f.hop * c.S ^ ⌜100000⌝) := by
  unfold relay
  (suffices q0 : (tally fun (i : Relay c) => OfNat.ofNat (nat_lit 0) + ((tally fun (i_1 : Slot f) => (tally fun (i_2 : Bit g f) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : LinkTags f × Charts g f b × Rolls g f × Receipts f) => i_2.2.val) (span fun (s : LinkTags f × Charts g f b × Rolls g f × Receipts f) => ((s.2.1
     (Base.shift g.toBase i.1 i_2.1.1 false) i_1).width (Base.link g.toBase i.1 i_2.1)).val)) + tally fun (i : Bit g f) => OfNat.ofNat (nat_lit 0)) + ((tally fun (i_1 : Slot f) => (tally fun (i_2 : Bit g f) => OfNat.ofNat
     (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : LinkTags f × Charts g f b × Rolls g f × Receipts f) => i_2.2.val) (span fun
     (s : LinkTags f × Charts g f b × Rolls g f × Receipts f) => ((s.2.1 (Base.shift g.toBase i.1 i_2.1.1 true) i_1).width (Base.link g.toBase i.1 i_2.1)).val)) + tally fun (i : Bit g f) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat
     (nat_lit 0))) + Focus.hop f * c.S ^ shield (OfNat.ofNat (nat_lit 50000))) ≤ Focus.hop f * c.S ^ shield (OfNat.ofNat (nat_lit 100000)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q1 := @Finite.of_fintype (Batch c) (Fin.fintype (count c))
      have q2 := @Finite.instSum _ _ (@Finite.of_fintype Unit PUnit.fintype) q1
      let q5 := g.toBase
      have q6 := @Finite.of_fintype (Base.Rung q5) (Fin.fintype q5.F.m)
      have q7 := @Finite.instProd _ _ q6 (@Euc.Frame.finite c.k q5.F)
      have q8 := @Finite.of_fintype (Fin (spool f)) (Fin.fintype (spool f))
      have q12 := fun (q11 : Slot f) => @Finite.of_fintype (Slot f) (Fin.fintype f.b)
      have q13 := @Pi.finite _ _ (@Finite.of_fintype (Slot f) (Fin.fintype f.b)) q12
      have q14 := @Pi.finite _ _ Bool.instFinite (fun (q10 : Bool) => q13)
      have q15 := @Finite.of_fintype (Base.Row q5) (Fin.fintype (q5.F.m + 1))
      have q18 := @Finite.instSum _ _ (@Finite.instProd _ _ q15 (@Finite.instProd _ _ (@Euc.Frame.finite c.k q5.F) (@Euc.Frame.finite c.k q5.F))) (@Finite.instProd _ _ Bool.instFinite q7)
      have q19 := @Finite.instProd _ _ Bool.instFinite (@Finite.of_fintype (Fin c.k) (Fin.fintype c.k))
      have q20 := @Key.bus_finite _ (@Finite.instSum _ _ q18 q19) (spool f) b
      have q21 := @Pi.finite _ _ (@Finite.of_fintype (Slot f) (Fin.fintype f.b)) (fun (q17 : Slot f) => q20)
      have q22 := @Pi.finite _ _ q15 (fun (q16 : Base.Row q5) => q21)
      have q27 := @Pi.finite _ _ q8 (fun (q26 : Fin (spool f)) => Bool.instFinite)
      have q28 := @Pi.finite _ _ Bool.instFinite (fun (q25 : Bool) => q27)
      have q29 := @Pi.finite _ _ (@Finite.instSum _ _ q18 q19) (fun (q24 : Base.Edge q5) => q28)
      have q30 := @Pi.finite _ _ (@Finite.of_fintype (Slot f) (Fin.fintype f.b)) (fun (q23 : Slot f) => q29)
      have q32 := @Finite.instProd _ _ q1 (@Finite.of_fintype (Slot f) (Fin.fintype f.b))
      have q34 := @Pi.finite _ _ q32 (fun (q33 : Address f) => q32)
      have q35 := @Pi.finite _ _ Bool.instFinite (fun (q31 : Bool) => q34)
      have q36 := @Finite.instProd _ _ q22 (@Finite.instProd _ _ q30 q35)
      have q37 := @Cost.own (LinkTags f × Charts g f b × Rolls g f × Receipts f) instBusProd
      have q38 := Cost.fst (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q37)
      let q42 := Deck.own (LinkTags f × Charts g f b × Rolls g f × Receipts f)
      have q73 := fun (q3 : Relay c) => have q51 := (fun (q4 : Slot f) => have q45 := (fun (q9 : Bit g f) => have q39 := (Cost.eval (Cost.eval q38 (Base.shift q5 q3.1 q9.1.1 false)) q4 :); have q40 := (Cost.map q39 (Key.bus_proj_width
        (Base.Edge q5) (spool f) b) :); have q41 := (Cost.map (Cost.eval q40 (Base.link q5 q3.1 q9.1)) (@Gates.fin_val (spool f + 1)) :); have q43 := (@Cost.const
        (LinkTags f × Charts g f b × Rolls g f × Receipts f) ℕ instBusNat q42 q9.2.val :); (@Cost.ltNat _ _ _ _ _ _ (@Finite.instProd _ _ q14 q36) q43 q41 :) :); have q46 := (@Cost.lam _ _ _ (@Finite.instProd _ _ q7 q8) _ _ _ _ q45 :);
        have q49 := (fun (q47 : Bit g f) => have q48 := (Cost.eval (@Cost.eval _ _ q42 _ _ _ _ (@Cost.fst _ _ _ _ _ _ q42 _ (@Cost.snd _ _ _ _ _ _ q42 _ (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q37))) q4) (Base.link q5 q3.1 q47.1) :);
        (Cost.eval (Cost.eval q48 false) q47.2 :) :); have q50 := (@Cost.lam _ _ _ (@Finite.instProd _ _ q7 q8) _ _ _ _ q49 :); (Cost.pair q46 q50 :) :); have q52 := (@Cost.lam _ _ _ (@Finite.of_fintype (Slot f)
        (Fin.fintype f.b)) _ _ _ _ q51 :); have q66 := (fun (q53 : Slot f) => have q60 := (fun (q54 : Bit g f) => have q55 := (Cost.eval (Cost.eval q38 (Base.shift q5 q3.1 q54.1.1 true)) q53 :); have q56 := (Cost.map q55 (Key.bus_proj_width
        (Base.Edge q5) (spool f) b) :); have q57 := (Cost.map (Cost.eval q56 (Base.link q5 q3.1 q54.1)) (@Gates.fin_val (spool f + 1)) :); have q58 := (@Cost.const
        (LinkTags f × Charts g f b × Rolls g f × Receipts f) ℕ instBusNat q42 q54.2.val :); (@Cost.ltNat _ _ _ _ _ _ (@Finite.instProd _ _ q14 q36) q58 q57 :) :); have q61 := (@Cost.lam _ _ _ (@Finite.instProd _ _ q7 q8) _ _ _ _ q60 :);
        have q64 := (fun (q62 : Bit g f) => have q63 := (Cost.eval (@Cost.eval _ _ q42 _ _ _ _ (@Cost.fst _ _ _ _ _ _ q42 _ (@Cost.snd _ _ _ _ _ _ q42 _ (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q37))) q53) (Base.link q5 q3.1 q62.1) :);
        (Cost.eval (Cost.eval q63 true) q62.2 :) :); have q65 := (@Cost.lam _ _ _ (@Finite.instProd _ _ q7 q8) _ _ _ _ q64 :); (Cost.pair q61 q65 :) :); have q67 := (@Cost.lam _ _ _ (@Finite.of_fintype (Slot f)
        (Fin.fintype f.b)) _ _ _ _ q66 :); have q68 := (Cost.eval (@Cost.snd _ _ _ _ _ _ q42 _ (@Cost.snd _ _ _ _ _ _ q42 _ (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q37))) q3.1 :); have q69 := (@Cost.pair _ _ _ _ _ _ _ _ (fun s =>
        packets g f q3.1 true s.2.1 s.2.2.1) _ q67 q68 :); have q70 := (@Cost.pair _ _ _ _ _ _ _ _ (fun s => packets g f q3.1 false s.2.1 s.2.2.1) _ q52 q69 :); have q71 := (Cost.eval (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q37) q3.1 :);
        have q72 := (Cost.map (Cost.pair q71 q70) (@courier_gates c g f qi1) :); (Cost.eval q72 q3.2 :)
      have q74 := @Cost.lam _ _ _ (@Finite.instProd _ _ Bool.instFinite q2) _ _ _ _ q73
      exact Cost.le q74 q0))
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := c.S ^ shield 100000
   let q3 := Focus.hop f * q2
   let q4 := count c
   have q5 := @Finite.instSum _ _ (@Finite.of_fintype Unit PUnit.fintype) (@Finite.of_fintype (Fin q4) (Fin.fintype q4))
   have q6 := @Finite.instProd _ _ Bool.instFinite q5
   have q7 := @Finite.of_fintype (Fin f.b) (Fin.fintype f.b)
   let q8 := g.toBase
   let q9 := q8.F
   let q10 := q9.m
   have q11 := @Finite.instProd _ _ (@Finite.of_fintype (Fin q10) (Fin.fintype q10)) (@Euc.Frame.finite c.k q9)
   have q12 := @Finite.of_fintype (Fin (spool f)) (Fin.fintype (spool f))
   have q13 := @Finite.instProd _ _ q11 q12
   let q14 := spool f + 1
   let q15 := tally fun (i : (Fin q10 × q9.Site) × Fin (spool f)) => OfNat.ofNat (nat_lit 0)
   let q16 := c.S ^ shield 50000
   let q17 := Focus.hop f * q16
   let q18 := tally fun (i : Bool × (Unit ⊕ Fin q4)) => OfNat.ofNat (nat_lit 0) + ((tally fun (i_1 : Fin f.b) => (tally fun (i_2 : (Fin q10 × q9.Site) × Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => i_2.2.val) (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => ((s.2.1 (Base.shift q8 i.1 i_2.1.1 false) i_1).width (Base.link q8 i.1 i_2.1)).val)) + q15) + ((tally fun (i_1 : Fin f.b) => (tally fun
     (i_2 : (Fin q10 × q9.Site) × Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin
     (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => i_2.2.val) (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin
     (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => ((s.2.1 (Base.shift q8 i.1 i_2.1.1 true) i_1).width
     (Base.link q8 i.1 i_2.1)).val)) + q15) + OfNat.ofNat (nat_lit 0))) + q17
   let q20 := 2 ^ f.bits
   let q21 := Oom.V q20
   let q22 := Oom.dot (Int.ofNat 1) q21 Oom.dotZ
   let q23 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) Oom.dotU q22
   let q25 := Oom.dot (Int.negSucc 0) q21 Oom.dotZ
   have q28 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000105000000000000099999999999999999999999999999999999979999999999999999999999999999999999999997)
   have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q21 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q30 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000105000000000000099999999999999999999999999999999999979999999999999999999999999999999999999996)
   have q31 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.negSucc 105000000000000099999999999999999999999999999999999979999999999999999999999999999999999999996)
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q30
   have q35 := fun (q19 : Oom.Miss false q23 → False) (q24 : Oom.Miss true (Oom.dot (Int.negSucc 105000000000000099999999999999999999999999999999999979999999999999999999999999999999999999996) Oom.dotU q25) → False) => have q33 := (fun
     (q27 : Oom.Holds false q23) => have q32 := (Oom.fuse_pos _ _ _ _ _ _ q31 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q27 :); (q24 q32 :) :);
     (Oom.pivot _ _ (fun (q26 : Oom.Miss false q23) => q19 q26) q33 :)
   let q37 := Oom.V c.M
   let q38 := Oom.dot (Int.ofNat 1) q37 Oom.dotZ
   let q39 := Oom.dot (Int.negSucc 999999999999999999) Oom.dotU q38
   have q44 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q45 := Oom.fuse_left _ _ _ _ _ _ q44 q21 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 q37 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
     (Int.ofNat 0))
   have q47 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
   have q48 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999)
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q47
   have q52 := fun (q36 : Oom.Miss false q39 → False) (q40 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q37 q22)) → False) (q41 : Oom.Miss false q23) => have q50 := (fun
     (q43 : Oom.Holds false q39) => have q49 := (Oom.fuse_pos _ _ _ _ _ _ q48 rfl rfl rfl false _ q41 q43 :); (q40 q49 :) :); (Oom.pivot _ _ (fun (q42 : Oom.Miss false q39) => q36 q42) q50 :)
   have q55 := fun (q53 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q37 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q37 _ _ rfl) q53)
   have q56 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q57 := Oom.fuse_left _ _ _ _ _ _ q56 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
   have q60 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
   have q61 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q60)
   have q62 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
   have q65 := Oom.fuse_pos _ _ _ _ _ _ q64 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q61
   have q66 := Oom.fuse_neg _ _ _ _ _ _ q59 rfl rfl rfl false false q65
   let q68 := Oom.V c.R0
   let q69 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q68 (Oom.dot (Int.negSucc 999999999999999999) q37 Oom.dotZ))
   have q74 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q75 := Oom.fuse_left _ _ _ _ _ _ q74 q21 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q76 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
   have q77 := Oom.fuse_right _ _ _ _ _ _ q75 q37 (Int.negSucc 999999999999999999)
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q76
   have q78 := Oom.fuse_cancel _ _ _ _ _ _ q77 q68 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q79 := Oom.fuse_both _ _ _ _ _ _ q78 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q83 := fun (q67 : Oom.Miss false q69 → False) (q70 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q68 q22)) → False) (q71 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q37 q22))) => have q81 := (fun (q73 : Oom.Holds false q69) =>
     have q80 := (Oom.fuse_pos _ _ _ _ _ _ q79 rfl rfl rfl false _ q71 q73 :); (q70 q80 :) :); (Oom.pivot _ _ (fun (q72 : Oom.Miss false q69) => q67 q72) q81 :)
   let q85 := Oom.V (shield 1000000000000000000 * c.M)
   have q87 := fun (q84 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q68 (Oom.dot (Int.negSucc 0) q85 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q85 q68 _ _ rfl) q84)
   have q88 := Oom.fuse_right _ _ _ _ _ _ q56 q37 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q89 := Oom.fuse_left _ _ _ _ _ _ q88 q85 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q90 := Oom.fuse_cancel _ _ _ _ _ _ q89 q68 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q91 := Oom.fuse_both _ _ _ _ _ _ q90 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q92 := Oom.fuse_cancel _ _ _ _ _ _ q62 q37 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q93 := Oom.fuse_cancel _ _ _ _ _ _ q92 q85 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q95 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q85 (Oom.dot (Int.negSucc 999999999999999999) q37 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000))
   have q96 := Oom.fuse_pos _ _ _ _ _ _ q94 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q95
   have q97 := Oom.fuse_neg _ _ _ _ _ _ q91 rfl rfl rfl false false q96
   let q99 := Oom.V c.dS
   let q100 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q99 (Oom.dot (Int.negSucc 999999999999999999999999999999999999) q68 Oom.dotZ))
   have q105 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q106 := Oom.fuse_left _ _ _ _ _ _ q105 q21 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q107 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
   have q108 := Oom.fuse_right _ _ _ _ _ _ q106 q68 (Int.negSucc 999999999999999999999999999999999999)
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q107
   have q109 := Oom.fuse_cancel _ _ _ _ _ _ q108 q99 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q114 := fun (q98 : Oom.Miss false q100 → False) (q101 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q99 q22)) → False) (q102 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q68 q22))) => have q112 := (fun (q104 : Oom.Holds false q100) =>
     have q111 := (Oom.fuse_pos _ _ _ _ _ _ q110 rfl rfl rfl false _ q102 q104 :); (q101 q111 :) :); (Oom.pivot _ _ (fun (q103 : Oom.Miss false q100) => q98 q103) q112 :)
   let q116 := Oom.V (shield 1000000000000000000 * c.R)
   have q118 := fun (q115 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q99 (Oom.dot (Int.negSucc 0) q116 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q116 q99 _ _ rfl) q115)
   have q119 := Oom.fuse_right _ _ _ _ _ _ q56 q68 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
   have q120 := Oom.fuse_left _ _ _ _ _ _ q119 q116 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q121 := Oom.fuse_cancel _ _ _ _ _ _ q120 q99 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q122 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q123 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
   have q124 := Oom.fuse_right _ _ _ _ _ _ q123 q68 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q125 := Oom.fuse_left _ _ _ _ _ _ q124 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q126 := Oom.fuse_cancel _ _ _ _ _ _ q125 q116 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q127 := Oom.fuse_both _ _ _ _ _ _ q126 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q129 := Oom.V (shield 1000000000000000000 * c.R0)
   have q131 := fun (q128 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q129 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q129 _ _ _ rfl) q128)
   have q132 := Oom.fuse_right _ _ _ _ _ _ q56 q68 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q133 := Oom.fuse_left _ _ _ _ _ _ q132 q129 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q134 := Oom.fuse_cancel _ _ _ _ _ _ q133 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q135 := Oom.fuse_both _ _ _ _ _ _ q134 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q136 := Oom.fuse_cancel _ _ _ _ _ _ q62 q68 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q137 := Oom.fuse_cancel _ _ _ _ _ _ q136 q129 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q139 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q129 (Oom.dot (Int.negSucc 999999999999999999) q68 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000))
   have q140 := Oom.fuse_pos _ _ _ _ _ _ q138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q139
   have q141 := Oom.fuse_neg _ _ _ _ _ _ q135 rfl rfl rfl false false q140
   have q142 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q131 q141)
   have q143 := Oom.fuse_cancel _ _ _ _ _ _ q136 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q145 := Oom.fuse_pos _ _ _ _ _ _ q144 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q142
   have q146 := Oom.fuse_neg _ _ _ _ _ _ q127 rfl rfl rfl false false q145
   have q147 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q116 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q146
   have q148 := Oom.fuse_cancel _ _ _ _ _ _ q62 q68 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
   have q149 := Oom.fuse_cancel _ _ _ _ _ _ q148 q116 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q150 := Oom.fuse_both _ _ _ _ _ _ q149 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q151 := Oom.fuse_pos _ _ _ _ _ _ q150 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q147)
   have q152 := Oom.fuse_neg _ _ _ _ _ _ q122 rfl rfl rfl false false q151
   let q154 := Oom.V c.S
   let q155 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q154 (Oom.dot (Int.negSucc 999999999999999999) q99 Oom.dotZ))
   have q160 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q161 := Oom.fuse_left _ _ _ _ _ _ q160 q21 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q162 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
   have q163 := Oom.fuse_right _ _ _ _ _ _ q161 q99 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q162
   have q164 := Oom.fuse_cancel _ _ _ _ _ _ q163 q154 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q169 := fun (q153 : Oom.Miss false q155 → False) (q156 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q154 q22)) → False)
     (q157 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q99 q22))) => have q167 := (fun (q159 : Oom.Holds false q155) =>
     have q166 := (Oom.fuse_pos _ _ _ _ _ _ q165 rfl rfl rfl false _ q157 q159 :); (q156 q166 :) :); (Oom.pivot _ _ (fun (q158 : Oom.Miss false q155) => q153 q158) q167 :)
   let q171 := Oom.V (shield 1000000000000000000 * c.dS)
   have q173 := fun (q170 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q154 (Oom.dot (Int.negSucc 0) q171 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q171 q154 _ _ rfl) q170)
   have q174 := Oom.fuse_right _ _ _ _ _ _ q56 q99 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q175 := Oom.fuse_left _ _ _ _ _ _ q174 q171 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q176 := Oom.fuse_cancel _ _ _ _ _ _ q175 q154 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q177 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q178 := Oom.fuse_cancel _ _ _ _ _ _ q62 q99 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q179 := Oom.fuse_cancel _ _ _ _ _ _ q178 q171 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q180 := Oom.fuse_both _ _ _ _ _ _ q179 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q181 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q171 (Oom.dot (Int.negSucc 999999999999999999) q99 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000))
   have q182 := Oom.fuse_pos _ _ _ _ _ _ q180 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q181
   have q183 := Oom.fuse_neg _ _ _ _ _ _ q177 rfl rfl rfl false false q182
   let q185 := Oom.V c.dp
   let q186 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q185 (Oom.dot (Int.negSucc 999999999999999999) q154 Oom.dotZ))
   have q191 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q192 := Oom.fuse_left _ _ _ _ _ _ q191 q21 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q193 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
   have q194 := Oom.fuse_right _ _ _ _ _ _ q192 q154 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q193
   have q195 := Oom.fuse_cancel _ _ _ _ _ _ q194 q185 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q196 := Oom.fuse_both _ _ _ _ _ _ q195 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q200 := fun (q184 : Oom.Miss false q186 → False) (q187 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999) q185 q22)) → False) (q188 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q154 q22))) => have q198 := (fun (q190 : Oom.Holds false q186) =>
     have q197 := (Oom.fuse_pos _ _ _ _ _ _ q196 rfl rfl rfl false _ q188 q190 :); (q187 q197 :) :); (Oom.pivot _ _ (fun (q189 : Oom.Miss false q186) => q184 q189) q198 :)
   let q202 := Oom.V (shield 1000000000000000000 * c.S)
   have q204 := fun (q201 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q185 (Oom.dot (Int.negSucc 0) q202 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q202 q185 _ _ rfl) q201)
   have q205 := Oom.fuse_right _ _ _ _ _ _ q56 q154 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q206 := Oom.fuse_left _ _ _ _ _ _ q205 q202 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q207 := Oom.fuse_cancel _ _ _ _ _ _ q206 q185 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q208 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q209 := Oom.fuse_cancel _ _ _ _ _ _ q62 q154 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q210 := Oom.fuse_cancel _ _ _ _ _ _ q209 q202 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q211 := Oom.fuse_both _ _ _ _ _ _ q210 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q212 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q202 (Oom.dot (Int.negSucc 999999999999999999) q154 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000))
   have q213 := Oom.fuse_pos _ _ _ _ _ _ q211 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q212
   have q214 := Oom.fuse_neg _ _ _ _ _ _ q208 rfl rfl rfl false false q213
   let q216 := Oom.V c.s
   let q217 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q216 (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999) q185 Oom.dotZ))
   have q222 := Oom.fuse_left _ _ _ _ _ _ q62 q21 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q223 := Oom.fuse_right _ _ _ _ _ _ q222 q185 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
   have q224 := Oom.fuse_cancel _ _ _ _ _ _ q223 q216 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q229 := fun (q215 : Oom.Miss false q217 → False) (q218 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q216 q22)) → False) (q219 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999) q185 q22))) => have q227 := (fun (q221 : Oom.Holds false q217) => have q226 := (Oom.fuse_pos _ _ _ _ _ _ q225 rfl rfl rfl false _ q219 q221 :); (q218 q226 :) :);
     (Oom.pivot _ _ (fun (q220 : Oom.Miss false q217) => q215 q220) q227 :)
   let q231 := Oom.V (shield 1000000000000000000 * c.dT)
   have q233 := fun (q230 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q216 (Oom.dot (Int.negSucc 0) q231 Oom.dotZ)))) => Oom.Laws.V_le _ _ (s_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q231 q216 _ _ rfl) q230)
   have q234 := Oom.fuse_right _ _ _ _ _ _ q56 q185 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
   have q235 := Oom.fuse_left _ _ _ _ _ _ q234 q231 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q236 := Oom.fuse_cancel _ _ _ _ _ _ q235 q216 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q237 := Oom.fuse_both _ _ _ _ _ _ q236 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q238 := Oom.fuse_right _ _ _ _ _ _ q123 q185 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
   have q239 := Oom.fuse_left _ _ _ _ _ _ q238 (Oom.V c.dT) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
   have q240 := Oom.fuse_cancel _ _ _ _ _ _ q239 q231 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q241 := Oom.fuse_both _ _ _ _ _ _ q240 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q243 := Oom.V (shield 1000000000000000000 * c.dJ)
   have q245 := fun (q242 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dT) (Oom.dot (Int.negSucc 0) q243 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q243 _ _ _ rfl) q242)
   have q246 := Oom.fuse_right _ _ _ _ _ _ q56 q185 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
   have q247 := Oom.fuse_left _ _ _ _ _ _ q246 q243 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q248 := Oom.fuse_cancel _ _ _ _ _ _ q247 (Oom.V c.dT) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q249 := Oom.fuse_both _ _ _ _ _ _ q248 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q250 := Oom.fuse_right _ _ _ _ _ _ q123 q185 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q251 := Oom.fuse_left _ _ _ _ _ _ q250 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q252 := Oom.fuse_cancel _ _ _ _ _ _ q251 q243 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q253 := Oom.fuse_both _ _ _ _ _ _ q252 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q255 := Oom.V (shield 1000000000000000000 * c.dp)
   have q257 := fun (q254 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) q255 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q255 _ _ _ rfl) q254)
   have q258 := Oom.fuse_right _ _ _ _ _ _ q56 q185 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q259 := Oom.fuse_left _ _ _ _ _ _ q258 q255 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q260 := Oom.fuse_cancel _ _ _ _ _ _ q259 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q261 := Oom.fuse_both _ _ _ _ _ _ q260 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q262 := Oom.fuse_cancel _ _ _ _ _ _ q62 q185 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q263 := Oom.fuse_cancel _ _ _ _ _ _ q262 q255 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q264 := Oom.fuse_both _ _ _ _ _ _ q263 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q265 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q255 (Oom.dot (Int.negSucc 999999999999999999) q185 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000))
   have q266 := Oom.fuse_pos _ _ _ _ _ _ q264 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q265
   have q267 := Oom.fuse_neg _ _ _ _ _ _ q261 rfl rfl rfl false false q266
   have q268 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q257 q267)
   have q269 := Oom.fuse_cancel _ _ _ _ _ _ q262 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q270 := Oom.fuse_both _ _ _ _ _ _ q269 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q271 := Oom.fuse_pos _ _ _ _ _ _ q270 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q268
   have q272 := Oom.fuse_neg _ _ _ _ _ _ q253 rfl rfl rfl false false q271
   have q273 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q243 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q272
   have q274 := Oom.fuse_cancel _ _ _ _ _ _ q62 q185 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
   have q275 := Oom.fuse_cancel _ _ _ _ _ _ q274 q243 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q276 := Oom.fuse_both _ _ _ _ _ _ q275 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q277 := Oom.fuse_pos _ _ _ _ _ _ q276 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q273)
   have q278 := Oom.fuse_neg _ _ _ _ _ _ q249 rfl rfl rfl false false q277
   have q279 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q245 q278)
   have q280 := Oom.fuse_cancel _ _ _ _ _ _ q274 (Oom.V c.dT) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q281 := Oom.fuse_both _ _ _ _ _ _ q280 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q282 := Oom.fuse_pos _ _ _ _ _ _ q281 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q279
   have q283 := Oom.fuse_neg _ _ _ _ _ _ q241 rfl rfl rfl false false q282
   have q284 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q231 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dT) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q283
   have q285 := Oom.fuse_cancel _ _ _ _ _ _ q62 q185 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
   have q286 := Oom.fuse_cancel _ _ _ _ _ _ q285 q231 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q287 := Oom.fuse_both _ _ _ _ _ _ q286 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q288 := Oom.fuse_pos _ _ _ _ _ _ q287 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q284)
   have q289 := Oom.fuse_neg _ _ _ _ _ _ q237 rfl rfl rfl false false q288
   let q291 := Oom.V f.d
   let q292 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q291 (Oom.dot (Int.negSucc 0) q216 Oom.dotZ))
   have q297 := Oom.fuse_right _ _ _ _ _ _ q222 q216 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q298 := Oom.fuse_cancel _ _ _ _ _ _ q297 q291 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q299 := Oom.fuse_both _ _ _ _ _ _ q298 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q303 := fun (q290 : Oom.Miss false q292 → False) (q293 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q291 q22)) → False) (q294 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q216 q22))) => have q301 := (fun (q296 : Oom.Holds false q292) => have q300 := (Oom.fuse_pos _ _ _ _ _ _ q299 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q294 q296 :); (q293 q300 :) :);
     (Oom.pivot _ _ (fun (q295 : Oom.Miss false q292) => q290 q295) q301 :)
   have q306 := fun (q304 : Oom.Miss false q292) => Oom.Laws.V_le _ _ (@Focus.d_low c f) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q216 q291 _ _ rfl) q304)
   have q307 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (@Focus.binary c f))
   have q308 := Oom.combine _ _ _ q229 (Oom.FM.Forward.lift1 _ _ q233 q289) (Oom.combine _ _ _ q303 q306 q307)
   have q309 := Oom.combine _ _ _ q200 (Oom.FM.Forward.lift1 _ _ q204 q214) q308
   have q310 := Oom.combine _ _ _ q169 (Oom.FM.Forward.lift1 _ _ q173 q183) q309
   have q311 := Oom.combine _ _ _ q114 (Oom.FM.Forward.lift1 _ _ q118 q152) q310
   have q312 := Oom.combine _ _ _ q83 (Oom.FM.Forward.lift1 _ _ q87 q97) q311
   have q313 := Oom.combine _ _ _ q52 (Oom.FM.Forward.lift1 _ _ q55 q66) q312
   have q319 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000100000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q320 := Oom.fuse_left _ _ _ _ _ _ q319 q21 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q321 := Oom.fuse_cancel _ _ _ _ _ _ q320 q37 (Int.negSucc 105000000000000099999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q322 := @Eq.refl ℤ (Int.negSucc 105000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q323 := Oom.fuse_both _ _ _ _ _ _ q321 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000) q322
   have q326 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 16666666666666666666666666666666666660000000000000000000000) (Int.ofNat 16666666666666666666666666666666666659999999999999999999999999999999999999999)
   have q327 := Oom.fuse_cancel _ _ _ _ _ _ q326 q37 (Int.negSucc 16666666666666666666666666666666666659999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q328 := @Eq.refl ℤ (Int.negSucc 16666666666666666666666666666666666659999999999999999999999999999999999999998)
   have q329 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q328
   have q331 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000099999999999999999999999999999999999980000000000000000000000) (Int.ofNat 1)
   have q332 := Oom.fuse_left _ _ _ _ _ _ q331 q21 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q333 := Oom.fuse_cancel _ _ _ _ _ _ q332 q37 (Int.negSucc 105000000000000099999999999999999999999999999999999979999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q334 := @Eq.refl ℤ (Int.negSucc 105000000000000099999999999999999999999999999999999979999999999999999999999999999999999999996)
   have q335 := Oom.fuse_both _ _ _ _ _ _ q333 Oom.dotU (Int.ofNat 3) (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000099999999999999999999999999999999999979999999999999999999999999999999999999996) q334
   have q337 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000099999999999999999999999999999999999980000000000000000000000) (Int.ofNat 105000000000000099999999999999999999999999999999999979999999999999999999999999999999999999997)
   have q338 := Oom.fuse_cancel _ _ _ _ _ _ q337 q37 (Int.negSucc 105000000000000099999999999999999999999999999999999979999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q339 := Oom.fuse_both _ _ _ _ _ _ q338 Oom.dotU (Int.ofNat 3) (Int.negSucc 999999999999999999) (Int.negSucc 0) q334
   have q341 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 99999999999999999999999999999999999978998000000000000000000) (Int.ofNat 99999999999999999999999999999999999978997999999999999999999999999999999999991)
   have q342 := Oom.fuse_cancel _ _ _ _ _ _ q341 q37 (Int.negSucc 99999999999999999999999999999999999978997999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q343 := @Eq.refl ℤ (Int.negSucc 99999999999999999999999999999999999978997999999999999999999999999999999999990)
   have q344 := Oom.fuse_both _ _ _ _ _ _ q342 Oom.dotU (Int.ofNat 9) (Int.negSucc 999999999999999999) (Int.negSucc 0) q343
   have q346 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999997899800000000000000000) (Int.ofNat 9999999999999999999999999999999999997899799999999999999999999999999999999999)
   have q347 := Oom.fuse_cancel _ _ _ _ _ _ q346 q37 (Int.negSucc 9999999999999999999999999999999999997899799999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q348 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999997899799999999999999999999999999999999998)
   have q349 := Oom.fuse_both _ _ _ _ _ _ q347 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q348
   have q351 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 99998999999999999999999999999999999978998000000000000000000) (Int.ofNat 99998999999999999999999999999999999978997999999999999999999999999999999999981)
   have q352 := Oom.fuse_cancel _ _ _ _ _ _ q351 q37 (Int.negSucc 99998999999999999999999999999999999978997999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q353 := @Eq.refl ℤ (Int.negSucc 99998999999999999999999999999999999978997999999999999999999999999999999999980)
   have q354 := Oom.fuse_both _ _ _ _ _ _ q352 Oom.dotU (Int.ofNat 19) (Int.negSucc 999999999999999999) (Int.negSucc 0) q353
   have q356 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 99999999999999999999999999999999999978997000000000000000000) (Int.ofNat 99999999999999999999999999999999999978996999999999999999999999999999999999979)
   have q357 := Oom.fuse_cancel _ _ _ _ _ _ q356 q37 (Int.negSucc 99999999999999999999999999999999999978996999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q358 := @Eq.refl ℤ (Int.negSucc 99999999999999999999999999999999999978996999999999999999999999999999999999978)
   have q359 := Oom.fuse_both _ _ _ _ _ _ q357 Oom.dotU (Int.ofNat 21) (Int.negSucc 999999999999999999) (Int.negSucc 0) q358
   have q361 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 99998999999999999999999999999999999978997999999999999999999) (Int.ofNat 99998999999999999999999999999999999978997999999999999999998999999999999999974)
   have q362 := Oom.fuse_cancel _ _ _ _ _ _ q361 q37 (Int.negSucc 99998999999999999999999999999999999978997999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q363 := @Eq.refl ℤ (Int.negSucc 99998999999999999999999999999999999978997999999999999999998999999999999999973)
   have q364 := Oom.fuse_both _ _ _ _ _ _ q362 Oom.dotU (Int.ofNat 26) (Int.negSucc 999999999999999999) (Int.negSucc 0) q363
   have q369 := fun (q314 : Oom.Miss false q39 → False) (q315 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 105000000000000099999999999999999999999999999999999999999999999999999999999) q37 q25)) → Oom.Miss true
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 16666666666666666666666666666666666659999999999999999999999) q37 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000099999999999999999999999999999999999979999999999999999999999) q37 q25)) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000099999999999999999999999999999999999979999999999999999999999) q37 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot
     (Int.negSucc 99999999999999999999999999999999999978997999999999999999999) q37 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 9999999999999999999999999999999999997899799999999999999999) q37 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot
     (Int.negSucc 99998999999999999999999999999999999978997999999999999999999) q37 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 21) Oom.dotU (Oom.dot
     (Int.negSucc 99999999999999999999999999999999999978996999999999999999999) q37 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 26) Oom.dotU (Oom.dot
     (Int.negSucc 99998999999999999999999999999999999978997999999999999999998) q37 Oom.dotZ)) → False) (q316 : Oom.Miss true (Oom.dot
     (Int.negSucc 105000000000000099999999999999999999999999999999999979999999999999999999999999999999999999996) Oom.dotU q25)) => have q324 := (Oom.weaken true true
     (Int.negSucc 105000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 105000000000000099999999999999999999999999999999999979999999999999999999999999999999999999996) q25 rfl q316 :);
     have q367 := (fun (q318 : Oom.Holds false q39) => have q325 := (Oom.fuse_pos _ _ _ _ _ _ q323 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q324 q318 :); have q330 := (Oom.fuse_pos _ _ _ _ _ _ q329
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q318 :); have q336 := (Oom.fuse_pos _ _ _ _ _ _ q335 rfl rfl rfl true _ q316 q318 :);
     have q340 := (Oom.fuse_pos _ _ _ _ _ _ q339 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q318 :); have q345 := (Oom.fuse_pos _ _ _ _ _ _ q344 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q318 :); have q350 := (Oom.fuse_pos _ _ _ _ _ _ q349 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q318 :); have q355 := (Oom.fuse_pos _ _ _ _ _ _ q354 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q318 :);
     have q360 := (Oom.fuse_pos _ _ _ _ _ _ q359 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q318 :); have q365 := (Oom.fuse_pos _ _ _ _ _ _ q364 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q318 :); (q315 q325 q330 q336 q340 q345 q350 q355 q360 q365 :) :); (Oom.pivot _ _ (fun (q317 : Oom.Miss false q39) => q314 q317) q367 :)
   have q383 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000100000000000000000000000000000000000000000) (Int.ofNat 1)
   have q384 := Oom.fuse_left _ _ _ _ _ _ q383 q21 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q385 := @Eq.refl ℤ (Int.negSucc 105000000000000099999999999999999999999999999999999999999999999999999999999)
   have q386 := Oom.fuse_right _ _ _ _ _ _ q384 q37 (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000099999999999999999999999999999999999999999999999999999999999) q385
   have q387 := Oom.fuse_cancel _ _ _ _ _ _ q386 q68 (Int.negSucc 105000000000000099999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q388 := Oom.fuse_both _ _ _ _ _ _ q387 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q390 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 16666666666666666666666666666666666660000) (Int.ofNat 1)
   have q391 := Oom.fuse_right _ _ _ _ _ _ q390 q37 (Int.negSucc 999999999999999999) (Int.negSucc 16666666666666666666666666666666666659999999999999999999999) rfl
   have q392 := Oom.fuse_cancel _ _ _ _ _ _ q391 q68 (Int.negSucc 16666666666666666666666666666666666659999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q393 := Oom.fuse_both _ _ _ _ _ _ q392 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q395 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000099999999999999999999999999999999999980000) (Int.ofNat 1)
   have q396 := Oom.fuse_left _ _ _ _ _ _ q395 q21 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q397 := @Eq.refl ℤ (Int.negSucc 105000000000000099999999999999999999999999999999999979999999999999999999999)
   have q398 := Oom.fuse_right _ _ _ _ _ _ q396 q37 (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000099999999999999999999999999999999999979999999999999999999999) q397
   have q399 := Oom.fuse_cancel _ _ _ _ _ _ q398 q68 (Int.negSucc 105000000000000099999999999999999999999999999999999979999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q400 := Oom.fuse_both _ _ _ _ _ _ q399 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
   have q402 := Oom.fuse_right _ _ _ _ _ _ q395 q37 (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000099999999999999999999999999999999999979999999999999999999999) rfl
   have q403 := Oom.fuse_cancel _ _ _ _ _ _ q402 q68 (Int.negSucc 105000000000000099999999999999999999999999999999999979999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q404 := Oom.fuse_both _ _ _ _ _ _ q403 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q406 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 99999999999999999999999999999999999978998) (Int.ofNat 1)
   have q407 := Oom.fuse_right _ _ _ _ _ _ q406 q37 (Int.negSucc 999999999999999999) (Int.negSucc 99999999999999999999999999999999999978997999999999999999999) rfl
   have q408 := Oom.fuse_cancel _ _ _ _ _ _ q407 q68 (Int.negSucc 99999999999999999999999999999999999978997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q409 := Oom.fuse_both _ _ _ _ _ _ q408 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q411 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 49999999999999999999999999999999999989499) (Int.ofNat 5)
   have q412 := Oom.fuse_right _ _ _ _ _ _ q411 q37 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999997899799999999999999999) rfl
   have q413 := Oom.fuse_cancel _ _ _ _ _ _ q412 q68 (Int.negSucc 49999999999999999999999999999999999989498) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q414 := Oom.fuse_both _ _ _ _ _ _ q413 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 5))
   have q416 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 99998999999999999999999999999999999978998) (Int.ofNat 1)
   have q417 := Oom.fuse_right _ _ _ _ _ _ q416 q37 (Int.negSucc 999999999999999999) (Int.negSucc 99998999999999999999999999999999999978997999999999999999999) rfl
   have q418 := Oom.fuse_cancel _ _ _ _ _ _ q417 q68 (Int.negSucc 99998999999999999999999999999999999978997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q419 := Oom.fuse_both _ _ _ _ _ _ q418 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
   have q421 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 99999999999999999999999999999999999978997) (Int.ofNat 1)
   have q422 := Oom.fuse_right _ _ _ _ _ _ q421 q37 (Int.negSucc 999999999999999999) (Int.negSucc 99999999999999999999999999999999999978996999999999999999999) rfl
   have q423 := Oom.fuse_cancel _ _ _ _ _ _ q422 q68 (Int.negSucc 99999999999999999999999999999999999978996) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q424 := Oom.fuse_both _ _ _ _ _ _ q423 Oom.dotU (Int.ofNat 21) (Int.ofNat 0) (Int.ofNat 21) (@Eq.refl ℤ (Int.ofNat 21))
   have q426 := Oom.fuse_both _ _ _ _ _ _ q416 q37 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 99998999999999999999999999999999999978997999999999999999998) rfl
   have q427 := Oom.fuse_cancel _ _ _ _ _ _ q426 q68 (Int.negSucc 99998999999999999999999999999999999978997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q428 := Oom.fuse_both _ _ _ _ _ _ q427 Oom.dotU (Int.ofNat 26) (Int.ofNat 0) (Int.ofNat 26) (@Eq.refl ℤ (Int.ofNat 26))
   have q433 := fun (q370 : Oom.Miss false q69 → False) (q371 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 105000000000000099999999999999999999999999999999999999999) q68 q25)) → Oom.Miss true (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 16666666666666666666666666666666666659999) q68 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000099999999999999999999999999999999999979999) q68 q25)) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000099999999999999999999999999999999999979999) q68 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 99999999999999999999999999999999999978997) q68 Oom.dotZ)) → Oom.Miss true
     (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 49999999999999999999999999999999999989498) q68 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot
     (Int.negSucc 99998999999999999999999999999999999978997) q68 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 21) Oom.dotU (Oom.dot (Int.negSucc 99999999999999999999999999999999999978996) q68 Oom.dotZ)) → Oom.Miss true (Oom.dot
     (Int.ofNat 26) Oom.dotU (Oom.dot (Int.negSucc 99998999999999999999999999999999999978997) q68 q38)) → False) (q372 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000099999999999999999999999999999999999999999999999999999999999) q37 q25))) (q373 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 16666666666666666666666666666666666659999999999999999999999) q37 Oom.dotZ))) (q374 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000099999999999999999999999999999999999979999999999999999999999) q37 q25))) (q375 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000099999999999999999999999999999999999979999999999999999999999) q37 Oom.dotZ))) (q376 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot
     (Int.negSucc 99999999999999999999999999999999999978997999999999999999999) q37 Oom.dotZ))) (q377 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 9999999999999999999999999999999999997899799999999999999999) q37 Oom.dotZ))) (q378 : Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot
     (Int.negSucc 99998999999999999999999999999999999978997999999999999999999) q37 Oom.dotZ))) (q379 : Oom.Miss true (Oom.dot (Int.ofNat 21) Oom.dotU (Oom.dot
     (Int.negSucc 99999999999999999999999999999999999978996999999999999999999) q37 Oom.dotZ))) (q380 : Oom.Miss true (Oom.dot (Int.ofNat 26) Oom.dotU (Oom.dot
     (Int.negSucc 99998999999999999999999999999999999978997999999999999999998) q37 Oom.dotZ))) => have q431 := (fun (q382 : Oom.Holds false q69) => have q389 := (Oom.fuse_pos _ _ _ _ _ _ q388 rfl rfl rfl true _ q372 q382 :);
     have q394 := (Oom.fuse_pos _ _ _ _ _ _ q393 rfl rfl rfl true _ q373 q382 :); have q401 := (Oom.fuse_pos _ _ _ _ _ _ q400 rfl rfl rfl true _ q374 q382 :); have q405 := (Oom.fuse_pos _ _ _ _ _ _ q404 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q375 q382 :); have q410 := (Oom.fuse_pos _ _ _ _ _ _ q409 rfl rfl rfl true _ q376 q382 :); have q415 := (Oom.fuse_pos _ _ _ _ _ _ q414 rfl rfl rfl true _ q377 q382 :);
     have q420 := (Oom.fuse_pos _ _ _ _ _ _ q419 rfl rfl rfl true _ q378 q382 :); have q425 := (Oom.fuse_pos _ _ _ _ _ _ q424 rfl rfl rfl true _ q379 q382 :); have q429 := (Oom.fuse_pos _ _ _ _ _ _ q428 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q380 q382 :); (q371 q389 q394 q401 q405 q410 q415 q420 q425 q429 :) :); (Oom.pivot _ _ (fun (q381 : Oom.Miss false q69) => q370 q381) q431 :)
   let q436 := Oom.dot (Int.ofNat 20000) q68 Oom.dotZ
   let q437 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 49999) q99 q436)
   let q438 := Oom.dot (Int.ofNat 20000) q68 q25
   let q439 := Oom.dot (Int.negSucc 99999) q99 (Oom.dot (Int.ofNat 21002) q68 Oom.dotZ)
   let q440 := Oom.dot (Int.ofNat 9) Oom.dotU q439
   let q441 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 49999) q99 (Oom.dot (Int.ofNat 10501) q68 Oom.dotZ))
   let q442 := Oom.dot (Int.negSucc 99998) q99 (Oom.dot (Int.ofNat 21002) q68 Oom.dotZ)
   let q443 := Oom.dot (Int.ofNat 19) Oom.dotU q442
   let q444 := Oom.dot (Int.ofNat 21) Oom.dotU (Oom.dot (Int.negSucc 99999) q99 (Oom.dot (Int.ofNat 21003) q68 Oom.dotZ))
   let q445 := Oom.dot (Int.ofNat 26) Oom.dotU (Oom.dot (Int.negSucc 99998) q99 (Oom.dot (Int.ofNat 21002) q68 q38))
   have q457 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000100000) (Int.ofNat 1)
   have q458 := Oom.fuse_left _ _ _ _ _ _ q457 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q459 := Oom.fuse_right _ _ _ _ _ _ q458 q68 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 105000000000000099999999999999999999999999999999999999999) rfl
   have q460 := Oom.fuse_cancel _ _ _ _ _ _ q459 q99 (Int.negSucc 105000000000000099999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q461 := Oom.fuse_both _ _ _ _ _ _ q460 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q463 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000) (Int.ofNat 3)
   have q464 := Oom.fuse_both _ _ _ _ _ _ q463 q68 (Int.ofNat 20000) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 16666666666666666666666666666666666659999) rfl
   have q465 := Oom.fuse_cancel _ _ _ _ _ _ q464 q99 (Int.negSucc 49999) (Int.ofNat 1) rfl
   have q466 := Oom.fuse_both _ _ _ _ _ _ q465 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 3))
   have q468 := Oom.fuse_both _ _ _ _ _ _ q458 q68 (Int.ofNat 20000) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 105000000000000099999999999999999999999999999999999979999) rfl
   have q469 := Oom.fuse_cancel _ _ _ _ _ _ q468 q99 (Int.negSucc 105000000000000099999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q470 := Oom.fuse_both _ _ _ _ _ _ q469 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q472 := Oom.fuse_both _ _ _ _ _ _ q457 q68 (Int.ofNat 20000) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 105000000000000099999999999999999999999999999999999979999) rfl
   have q473 := Oom.fuse_cancel _ _ _ _ _ _ q472 q99 (Int.negSucc 105000000000000099999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q474 := Oom.fuse_both _ _ _ _ _ _ q473 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q476 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100000) (Int.ofNat 1)
   have q477 := Oom.fuse_both _ _ _ _ _ _ q476 q68 (Int.ofNat 21002) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 99999999999999999999999999999999999978997) rfl
   have q478 := Oom.fuse_cancel _ _ _ _ _ _ q477 q99 (Int.negSucc 99999) (Int.ofNat 1) rfl
   have q479 := Oom.fuse_both _ _ _ _ _ _ q478 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q481 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000) (Int.ofNat 1)
   have q482 := Oom.fuse_both _ _ _ _ _ _ q481 q68 (Int.ofNat 10501) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 49999999999999999999999999999999999989498) rfl
   have q483 := Oom.fuse_cancel _ _ _ _ _ _ q482 q99 (Int.negSucc 49999) (Int.ofNat 1) rfl
   have q484 := Oom.fuse_both _ _ _ _ _ _ q483 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q486 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 99999) (Int.ofNat 1)
   have q487 := Oom.fuse_both _ _ _ _ _ _ q486 q68 (Int.ofNat 21002) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 99998999999999999999999999999999999978997) rfl
   have q488 := Oom.fuse_cancel _ _ _ _ _ _ q487 q99 (Int.negSucc 99998) (Int.ofNat 1) rfl
   have q489 := Oom.fuse_both _ _ _ _ _ _ q488 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
   have q491 := Oom.fuse_both _ _ _ _ _ _ q476 q68 (Int.ofNat 21003) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 99999999999999999999999999999999999978996) rfl
   have q492 := Oom.fuse_cancel _ _ _ _ _ _ q491 q99 (Int.negSucc 99999) (Int.ofNat 1) rfl
   have q493 := Oom.fuse_both _ _ _ _ _ _ q492 Oom.dotU (Int.ofNat 21) (Int.ofNat 0) (Int.ofNat 21) (@Eq.refl ℤ (Int.ofNat 21))
   have q495 := Oom.fuse_left _ _ _ _ _ _ q486 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q496 := Oom.fuse_both _ _ _ _ _ _ q495 q68 (Int.ofNat 21002) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 99998999999999999999999999999999999978997) rfl
   have q497 := Oom.fuse_cancel _ _ _ _ _ _ q496 q99 (Int.negSucc 99998) (Int.ofNat 1) rfl
   have q498 := Oom.fuse_both _ _ _ _ _ _ q497 Oom.dotU (Int.ofNat 26) (Int.ofNat 0) (Int.ofNat 26) (@Eq.refl ℤ (Int.ofNat 26))
   have q503 := fun (q434 : Oom.Miss false q100 → False) (q435 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 105000000000000099999) q99 q25)) → Oom.Miss true q437 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU
     (Oom.dot (Int.negSucc 105000000000000099999) q99 q438)) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000099999) q99 q436)) → Oom.Miss true q440 → Oom.Miss true q441 → Oom.Miss true q443 → Oom.Miss true q444 → Oom.Miss true q445 → False) (q446 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000099999999999999999999999999999999999999999) q68 q25))) (q447 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 16666666666666666666666666666666666659999) q68 Oom.dotZ)))
     (q448 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 105000000000000099999999999999999999999999999999999979999) q68 q25))) (q449 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000099999999999999999999999999999999999979999) q68 Oom.dotZ))) (q450 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 99999999999999999999999999999999999978997) q68 Oom.dotZ)))
     (q451 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 49999999999999999999999999999999999989498) q68 Oom.dotZ))) (q452 : Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot
     (Int.negSucc 99998999999999999999999999999999999978997) q68 Oom.dotZ))) (q453 : Oom.Miss true (Oom.dot (Int.ofNat 21) Oom.dotU (Oom.dot (Int.negSucc 99999999999999999999999999999999999978996) q68 Oom.dotZ))) (q454 : Oom.Miss true
     (Oom.dot (Int.ofNat 26) Oom.dotU (Oom.dot (Int.negSucc 99998999999999999999999999999999999978997) q68 q38))) => have q501 := (fun (q456 : Oom.Holds false q100) =>
     have q462 := (Oom.fuse_pos _ _ _ _ _ _ q461 rfl rfl rfl true _ q446 q456 :); have q467 := (Oom.fuse_pos _ _ _ _ _ _ q466 rfl rfl rfl true _ q447 q456 :); have q471 := (Oom.fuse_pos _ _ _ _ _ _ q470 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q448 q456 :); have q475 := (Oom.fuse_pos _ _ _ _ _ _ q474 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q449 q456 :);
     have q480 := (Oom.fuse_pos _ _ _ _ _ _ q479 rfl rfl rfl true _ q450 q456 :); have q485 := (Oom.fuse_pos _ _ _ _ _ _ q484 rfl rfl rfl true _ q451 q456 :); have q490 := (Oom.fuse_pos _ _ _ _ _ _ q489 rfl rfl rfl true _ q452 q456 :);
     have q494 := (Oom.fuse_pos _ _ _ _ _ _ q493 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q453 q456 :); have q499 := (Oom.fuse_pos _ _ _ _ _ _ q498 rfl rfl rfl true _ q454 q456 :);
     (q435 q462 q467 q471 q475 q480 q485 q490 q494 q499 :) :); (Oom.pivot _ _ (fun (q455 : Oom.Miss false q100) => q434 q455) q501 :)
   let q506 := Oom.dot (Int.negSucc 99999) q99 q25
   let q507 := Oom.dot (Int.negSucc 99999) q99 q438
   let q508 := Oom.dot (Int.negSucc 99999) q99 q436
   have q520 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105) (Int.ofNat 1)
   have q521 := Oom.fuse_left _ _ _ _ _ _ q520 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q522 := Oom.fuse_both _ _ _ _ _ _ q521 q99 (Int.negSucc 99999) (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000099999) rfl
   have q523 := Oom.fuse_cancel _ _ _ _ _ _ q522 q154 (Int.negSucc 104) (Int.ofNat 1) rfl
   have q524 := Oom.fuse_both _ _ _ _ _ _ q523 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q526 := Oom.fuse_left _ _ _ _ _ _ q521 q68 (Int.ofNat 20000) (Int.ofNat 20000) rfl
   have q527 := Oom.fuse_both _ _ _ _ _ _ q526 q99 (Int.negSucc 99999) (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000099999) rfl
   have q528 := Oom.fuse_cancel _ _ _ _ _ _ q527 q154 (Int.negSucc 104) (Int.ofNat 1) rfl
   have q529 := Oom.fuse_both _ _ _ _ _ _ q528 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q531 := Oom.fuse_left _ _ _ _ _ _ q520 q68 (Int.ofNat 20000) (Int.ofNat 20000) rfl
   have q532 := Oom.fuse_both _ _ _ _ _ _ q531 q99 (Int.negSucc 99999) (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000099999) rfl
   have q533 := Oom.fuse_cancel _ _ _ _ _ _ q532 q154 (Int.negSucc 104) (Int.ofNat 1) rfl
   have q534 := Oom.fuse_both _ _ _ _ _ _ q533 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q539 := fun (q504 : Oom.Miss false q155 → False) (q505 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 104) q154 q506)) → Oom.Miss true q437 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.negSucc 104) q154 q507)) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 104) q154 q508)) → Oom.Miss true q440 → Oom.Miss true q441 → Oom.Miss true q443 → Oom.Miss true q444 → Oom.Miss true q445 → False)
     (q509 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 105000000000000099999) q99 q25))) (q510 : Oom.Miss true q437) (q511 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000099999) q99 q438))) (q512 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 105000000000000099999) q99 q436))) (q513 : Oom.Miss true q440) (q514 : Oom.Miss true q441)
     (q515 : Oom.Miss true q443) (q516 : Oom.Miss true q444) (q517 : Oom.Miss true q445) => have q537 := (fun (q519 : Oom.Holds false q155) => have q525 := (Oom.fuse_pos _ _ _ _ _ _ q524 rfl rfl rfl true _ q509 q519 :);
     have q530 := (Oom.fuse_pos _ _ _ _ _ _ q529 rfl rfl rfl true _ q511 q519 :); have q535 := (Oom.fuse_pos _ _ _ _ _ _ q534 rfl rfl rfl true _ q512 q519 :); (q505 q525 q510 q530 q535 q513 q514 q515 q516 q517 :) :);
     (Oom.pivot _ _ (fun (q518 : Oom.Miss false q155) => q504 q518) q537 :)
   let q541 := Oom.V f.bits
   let q542 := Oom.dot (Int.negSucc 0) q154 Oom.dotZ
   let q543 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q541 q542)
   let q545 := Oom.dot (Int.negSucc 0) q541 (Oom.dot (Int.negSucc 103) q154 q506)
   let q546 := Oom.dot (Int.negSucc 0) Oom.dotU q545
   let q547 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q541 (Oom.dot (Int.negSucc 103) q154 q507))
   let q548 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q541 (Oom.dot (Int.negSucc 103) q154 q508))
   have q560 := Oom.fuse_left _ _ _ _ _ _ q62 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q561 := Oom.fuse_left _ _ _ _ _ _ q560 q99 (Int.negSucc 99999) (Int.negSucc 99999) rfl
   have q562 := Oom.fuse_both _ _ _ _ _ _ q561 q154 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
   have q563 := Oom.fuse_cancel _ _ _ _ _ _ q562 q541 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q564 := Oom.fuse_both _ _ _ _ _ _ q563 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q566 := Oom.fuse_left _ _ _ _ _ _ q560 q68 (Int.ofNat 20000) (Int.ofNat 20000) rfl
   have q567 := Oom.fuse_left _ _ _ _ _ _ q566 q99 (Int.negSucc 99999) (Int.negSucc 99999) rfl
   have q568 := Oom.fuse_both _ _ _ _ _ _ q567 q154 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
   have q569 := Oom.fuse_cancel _ _ _ _ _ _ q568 q541 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q570 := Oom.fuse_both _ _ _ _ _ _ q569 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
   have q572 := Oom.fuse_left _ _ _ _ _ _ q62 q68 (Int.ofNat 20000) (Int.ofNat 20000) rfl
   have q573 := Oom.fuse_left _ _ _ _ _ _ q572 q99 (Int.negSucc 99999) (Int.negSucc 99999) rfl
   have q574 := Oom.fuse_both _ _ _ _ _ _ q573 q154 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
   have q575 := Oom.fuse_cancel _ _ _ _ _ _ q574 q541 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q576 := Oom.fuse_both _ _ _ _ _ _ q575 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
   have q581 := fun (q540 : Oom.Miss false q543 → False)
     (q544 : Oom.Miss true q546 → Oom.Miss true q437 → Oom.Miss true q547 → Oom.Miss true q548 → Oom.Miss true q440 → Oom.Miss true q441 → Oom.Miss true q443 → Oom.Miss true q444 → Oom.Miss true q445 → False) (q549 : Oom.Miss true (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 104) q154 q506))) (q550 : Oom.Miss true q437) (q551 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 104) q154 q507))) (q552 : Oom.Miss true (Oom.dot
     (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 104) q154 q508))) (q553 : Oom.Miss true q440) (q554 : Oom.Miss true q441) (q555 : Oom.Miss true q443) (q556 : Oom.Miss true q444) (q557 : Oom.Miss true q445) => have q579 := (fun
     (q559 : Oom.Holds false q543) => have q565 := (Oom.fuse_pos _ _ _ _ _ _ q564 rfl rfl rfl true _ q549 q559 :); have q571 := (Oom.fuse_pos _ _ _ _ _ _ q570 rfl rfl rfl true _ q551 q559 :);
     have q577 := (Oom.fuse_pos _ _ _ _ _ _ q576 rfl rfl rfl true _ q552 q559 :); (q544 q565 q550 q571 q577 q553 q554 q555 q556 q557 :) :); (Oom.pivot _ _ (fun (q558 : Oom.Miss false q543) => q540 q558) q579 :)
   let q583 := Oom.L c.s
   let q584 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q583 q542)
   have q589 := Oom.fuse_right _ _ _ _ _ _ q62 q154 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q590 := Oom.fuse_left _ _ _ _ _ _ q589 q541 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q591 := Oom.fuse_cancel _ _ _ _ _ _ q590 q583 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q592 := Oom.fuse_both _ _ _ _ _ _ q591 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q596 := fun (q582 : Oom.Miss false q584 → False) (q585 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q583 (Oom.dot (Int.ofNat 1) q541 Oom.dotZ))) → False) (q586 : Oom.Miss false q543) => have q594 := (fun
     (q588 : Oom.Holds false q584) => have q593 := (Oom.fuse_pos _ _ _ _ _ _ q592 rfl rfl rfl false _ q586 q588 :); (q585 q593 :) :); (Oom.pivot _ _ (fun (q587 : Oom.Miss false q584) => q582 q587) q594 :)
   let q598 := Oom.L (2 ^ c.S)
   have q600 := fun (q597 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q583 (Oom.dot (Int.negSucc 0) q598 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.s_eq c)))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q598 q583 _ _ rfl) q597)
   have q601 := Oom.fuse_right _ _ _ _ _ _ q56 q154 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q602 := Oom.fuse_left _ _ _ _ _ _ q601 q598 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q603 := Oom.fuse_cancel _ _ _ _ _ _ q602 q583 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q604 := Oom.fuse_both _ _ _ _ _ _ q603 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q605 := Oom.fuse_cancel _ _ _ _ _ _ q62 q154 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q606 := Oom.fuse_cancel _ _ _ _ _ _ q605 q598 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q607 := Oom.fuse_both _ _ _ _ _ _ q606 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q608 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q598 q542)) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S)))
   have q609 := Oom.fuse_pos _ _ _ _ _ _ q607 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q608
   have q610 := Oom.fuse_neg _ _ _ _ _ _ q604 rfl rfl rfl false false q609
   let q612 := Oom.L f.d
   let q613 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q612 (Oom.dot (Int.negSucc 0) q583 Oom.dotZ))
   have q618 := Oom.fuse_left _ _ _ _ _ _ q62 q541 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q619 := Oom.fuse_right _ _ _ _ _ _ q618 q583 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q620 := Oom.fuse_cancel _ _ _ _ _ _ q619 q612 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q621 := Oom.fuse_both _ _ _ _ _ _ q620 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q625 := fun (q611 : Oom.Miss false q613 → False) (q614 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q612 (Oom.dot (Int.ofNat 1) q541 Oom.dotZ))) → False) (q615 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q583 (Oom.dot (Int.ofNat 1) q541 Oom.dotZ)))) => have q623 := (fun (q617 : Oom.Holds false q613) => have q622 := (Oom.fuse_pos _ _ _ _ _ _ q621 rfl rfl rfl false _ q615 q617 :);
     (q614 q622 :) :); (Oom.pivot _ _ (fun (q616 : Oom.Miss false q613) => q611 q616) q623 :)
   have q628 := fun (q626 : Oom.Miss false q613) => Oom.Laws.L_leRow _ _ (@Focus.d_low c f) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q583 q612 _ _ rfl) q626)
   have q629 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.binary c f))
   have q630 := Oom.fuse_right _ _ _ _ _ _ q56 q541 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q631 := Oom.L q20
   have q632 := Oom.fuse_left _ _ _ _ _ _ q630 q631 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q633 := Oom.fuse_cancel _ _ _ _ _ _ q632 q612 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q634 := Oom.fuse_both _ _ _ _ _ _ q633 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q635 := Oom.fuse_cancel _ _ _ _ _ _ q62 q541 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q636 := Oom.fuse_cancel _ _ _ _ _ _ q635 q631 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q637 := Oom.fuse_both _ _ _ _ _ _ q636 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q638 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q631 (Oom.dot (Int.ofNat 1) q541 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q20))
   have q639 := Oom.fuse_pos _ _ _ _ _ _ q637 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q638
   have q640 := Oom.fuse_neg _ _ _ _ _ _ q634 rfl rfl rfl false false q639
   have q641 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q612 (Oom.dot (Int.ofNat 1) q631 Oom.dotZ)))) _ q629 q640
   have q642 := Oom.combine _ _ _ q596 (Oom.FM.Forward.lift1 _ _ q600 q610) (Oom.combine _ _ _ q625 q628 q641)
   let q644 := Oom.L c.M
   let q645 := Oom.dot (Int.ofNat 26) Oom.dotU (Oom.dot (Int.ofNat 1) q644 q442)
   have q660 := Oom.fuse_left _ _ _ _ _ _ q62 q37 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q661 := Oom.fuse_right _ _ _ _ _ _ q660 q68 (Int.ofNat 21002) (Int.ofNat 21002) rfl
   have q662 := Oom.fuse_right _ _ _ _ _ _ q661 q99 (Int.negSucc 99998) (Int.negSucc 99998) rfl
   have q663 := Oom.fuse_cancel _ _ _ _ _ _ q662 q644 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q664 := Oom.fuse_both _ _ _ _ _ _ q663 Oom.dotU (Int.ofNat 0) (Int.ofNat 26) (Int.ofNat 26) rfl
   have q667 := fun (q643 : Oom.Miss true q546 → Oom.Miss true q437 → Oom.Miss true q547 → Oom.Miss true q548 → Oom.Miss true q440 → Oom.Miss true q441 → Oom.Miss true q645 → Oom.Miss true q443 → Oom.Miss true q444 → False)
     (q646 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q644 q38)) → False) (q647 : Oom.Miss true q546) (q648 : Oom.Miss true q437) (q649 : Oom.Miss true q547) (q650 : Oom.Miss true q548)
     (q651 : Oom.Miss true q440) (q652 : Oom.Miss true q441) (q653 : Oom.Miss true q443) (q654 : Oom.Miss true q444) (q655 : Oom.Miss true q445) => have q658 := (fun (q656 : Oom.Miss true q645) =>
     q643 q647 q648 q649 q650 q651 q652 q656 q653 q654 :); have q666 := (fun (q659 : Oom.Holds true q645) => have q665 := (Oom.fuse_pos _ _ _ _ _ _ q664 rfl rfl rfl false _ q655 q659 :); (q646 q665 :) :); (Oom.pivot _ _ q658 q666 :)
   let q669 := Oom.L c.R0
   let q670 := Oom.dot (Int.ofNat 21) Oom.dotU (Oom.dot (Int.ofNat 1) q669 q439)
   have q685 := Oom.fuse_both _ _ _ _ _ _ q62 q68 (Int.ofNat 1) (Int.ofNat 21002) (Int.ofNat 21003) rfl
   have q686 := Oom.fuse_right _ _ _ _ _ _ q685 q99 (Int.negSucc 99999) (Int.negSucc 99999) rfl
   have q687 := Oom.fuse_cancel _ _ _ _ _ _ q686 q669 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q688 := Oom.fuse_both _ _ _ _ _ _ q687 Oom.dotU (Int.ofNat 0) (Int.ofNat 21) (Int.ofNat 21) (@Eq.refl ℤ (Int.ofNat 21))
   have q691 := fun (q668 : Oom.Miss true q546 → Oom.Miss true q437 → Oom.Miss true q547 → Oom.Miss true q548 → Oom.Miss true q440 → Oom.Miss true q441 → Oom.Miss true q670 → Oom.Miss true q645 → Oom.Miss true q443 → False)
     (q671 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q669 (Oom.dot (Int.ofNat 1) q68 Oom.dotZ))) → False) (q672 : Oom.Miss true q546) (q673 : Oom.Miss true q437) (q674 : Oom.Miss true q547)
     (q675 : Oom.Miss true q548) (q676 : Oom.Miss true q440) (q677 : Oom.Miss true q441) (q678 : Oom.Miss true q645) (q679 : Oom.Miss true q443) (q680 : Oom.Miss true q444) => have q683 := (fun (q681 : Oom.Miss true q670) =>
     q668 q672 q673 q674 q675 q676 q677 q681 q678 q679 :); have q690 := (fun (q684 : Oom.Holds true q670) => have q689 := (Oom.fuse_pos _ _ _ _ _ _ q688 rfl rfl rfl false _ q680 q684 :); (q671 q689 :) :); (Oom.pivot _ _ q683 q690 :)
   have q706 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
   have q707 := Oom.fuse_left _ _ _ _ _ _ q706 q68 (Int.ofNat 21002) (Int.ofNat 10501) rfl
   have q708 := Oom.fuse_left _ _ _ _ _ _ q707 q99 (Int.negSucc 99999) (Int.negSucc 49999) rfl
   have q709 := Oom.fuse_cancel _ _ _ _ _ _ q708 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q710 := Oom.fuse_both _ _ _ _ _ _ q709 Oom.dotU (Int.ofNat 10) (Int.ofNat 0) (Int.ofNat 5) rfl
   have q714 := fun (q692 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False)
     (q693 : Oom.Miss true q546 → Oom.Miss true q437 → Oom.Miss true q547 → Oom.Miss true q548 → Oom.Miss true q440 → Oom.Miss true (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L 1) q439)) → Oom.Miss true q670 → Oom.Miss true q645 → Oom.Miss true q443 → False) (q694 : Oom.Miss true q546) (q695 : Oom.Miss true q437) (q696 : Oom.Miss true q547) (q697 : Oom.Miss true q548) (q698 : Oom.Miss true q440)
     (q699 : Oom.Miss true q441) (q700 : Oom.Miss true q670) (q701 : Oom.Miss true q645) (q702 : Oom.Miss true q443) => have q704 := (fun (q703 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 1) Oom.dotZ))) => q692 q703 :); have q713 := (fun (q705 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) =>
     have q711 := (Oom.fuse_pos _ _ _ _ _ _ q710 rfl rfl rfl true _ q699 q705 :); (q693 q694 q695 q696 q697 q698 q711 q700 q701 q702 :) :); (Oom.pivot _ _ q704 q713 :)
   have q715 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
   let q717 := Oom.L (Nat.card (Bool × (Unit ⊕ Fin q4)))
   let q718 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q717 q436)
   let q720 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q717 (Oom.dot (Int.negSucc 49999) q99 Oom.dotZ))
   let q721 := Oom.dot (Int.ofNat 1) q717 q545
   let q722 := Oom.dot (Int.ofNat 1) Oom.dotU q721
   let q723 := Oom.dot (Int.ofNat 1002) q68 Oom.dotZ
   let q724 := Oom.dot (Int.negSucc 99999) q99 q723
   let q725 := Oom.dot (Int.negSucc 99998) q99 q723
   have q737 := Oom.fuse_right _ _ _ _ _ _ q62 q68 (Int.ofNat 20000) (Int.ofNat 20000) rfl
   have q738 := Oom.fuse_left _ _ _ _ _ _ q737 q99 (Int.negSucc 49999) (Int.negSucc 49999) rfl
   have q739 := Oom.fuse_cancel _ _ _ _ _ _ q738 q717 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q740 := Oom.fuse_both _ _ _ _ _ _ q739 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q742 := Oom.fuse_right _ _ _ _ _ _ q560 q68 (Int.ofNat 20000) (Int.ofNat 20000) rfl
   have q743 := Oom.fuse_left _ _ _ _ _ _ q742 q99 (Int.negSucc 99999) (Int.negSucc 99999) rfl
   have q744 := Oom.fuse_left _ _ _ _ _ _ q743 q154 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q745 := Oom.fuse_left _ _ _ _ _ _ q744 q541 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q746 := Oom.fuse_cancel _ _ _ _ _ _ q745 q717 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q747 := Oom.fuse_both _ _ _ _ _ _ q746 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) rfl
   have q749 := Oom.fuse_left _ _ _ _ _ _ q737 q99 (Int.negSucc 99999) (Int.negSucc 99999) rfl
   have q750 := Oom.fuse_left _ _ _ _ _ _ q749 q154 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q751 := Oom.fuse_left _ _ _ _ _ _ q750 q541 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q752 := Oom.fuse_cancel _ _ _ _ _ _ q751 q717 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q753 := Oom.fuse_both _ _ _ _ _ _ q752 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) rfl
   have q755 := Oom.fuse_both _ _ _ _ _ _ q62 q68 (Int.ofNat 1002) (Int.ofNat 20000) (Int.ofNat 21002) rfl
   have q756 := Oom.fuse_left _ _ _ _ _ _ q755 q99 (Int.negSucc 99999) (Int.negSucc 99999) rfl
   have q757 := Oom.fuse_cancel _ _ _ _ _ _ q756 q717 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q758 := Oom.fuse_both _ _ _ _ _ _ q757 Oom.dotU (Int.ofNat 7) (Int.ofNat 2) (Int.ofNat 9) rfl
   have q760 := Oom.fuse_left _ _ _ _ _ _ q756 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q761 := Oom.fuse_cancel _ _ _ _ _ _ q760 q717 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q762 := Oom.fuse_both _ _ _ _ _ _ q761 Oom.dotU (Int.ofNat 8) (Int.ofNat 2) (Int.ofNat 10) (@Eq.refl ℤ (Int.ofNat 10))
   have q764 := Oom.fuse_left _ _ _ _ _ _ q756 q669 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q765 := Oom.fuse_cancel _ _ _ _ _ _ q764 q717 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q766 := Oom.fuse_both _ _ _ _ _ _ q765 Oom.dotU (Int.ofNat 19) (Int.ofNat 2) (Int.ofNat 21) (@Eq.refl ℤ (Int.ofNat 21))
   have q768 := Oom.fuse_left _ _ _ _ _ _ q755 q99 (Int.negSucc 99998) (Int.negSucc 99998) rfl
   have q769 := Oom.fuse_left _ _ _ _ _ _ q768 q644 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q770 := Oom.fuse_cancel _ _ _ _ _ _ q769 q717 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q771 := Oom.fuse_both _ _ _ _ _ _ q770 Oom.dotU (Int.ofNat 24) (Int.ofNat 2) (Int.ofNat 26) (@Eq.refl ℤ (Int.ofNat 26))
   have q776 := fun (q716 : Oom.Miss false q718 → False) (q719 : Oom.Miss true q546 → Oom.Miss true q720 → Oom.Miss true q722 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q717 (Oom.dot (Int.negSucc 0) q541 (Oom.dot
     (Int.negSucc 103) q154 (Oom.dot (Int.negSucc 99999) q99 Oom.dotZ))))) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.ofNat 1) q717 q724)) → Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.ofNat 1) q717
     (Oom.dot (Int.ofNat 1) (Oom.L 1) q724))) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.ofNat 1) q717 (Oom.dot (Int.ofNat 1) q669 q724))) → Oom.Miss true (Oom.dot (Int.ofNat 24) Oom.dotU (Oom.dot (Int.ofNat 1) q717
     (Oom.dot (Int.ofNat 1) q644 q725))) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.ofNat 1) q717 q725)) → False) (q726 : Oom.Miss true q546) (q727 : Oom.Miss true q437) (q728 : Oom.Miss true q547)
     (q729 : Oom.Miss true q548) (q730 : Oom.Miss true q440) (q731 : Oom.Miss true (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) q439))) (q732 : Oom.Miss true q670) (q733 : Oom.Miss true q645)
     (q734 : Oom.Miss true q443) => have q774 := (fun (q736 : Oom.Holds false q718) => have q741 := (Oom.fuse_pos _ _ _ _ _ _ q740 rfl rfl rfl true _ q727 q736 :); have q748 := (Oom.fuse_pos _ _ _ _ _ _ q747 rfl rfl rfl true _ q728 q736 :);
     have q754 := (Oom.fuse_pos _ _ _ _ _ _ q753 rfl rfl rfl true _ q729 q736 :); have q759 := (Oom.fuse_pos _ _ _ _ _ _ q758 rfl rfl rfl true _ q730 q736 :); have q763 := (Oom.fuse_pos _ _ _ _ _ _ q762 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q731 q736 :); have q767 := (Oom.fuse_pos _ _ _ _ _ _ q766 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q732 q736 :);
     have q772 := (Oom.fuse_pos _ _ _ _ _ _ q771 rfl rfl rfl true _ q733 q736 :); (q719 q726 q741 q748 q754 q759 q763 q767 q772 (@Oom.fuse_pos _ _ _ _ q718 q443 (@Oom.fuse_both _ _ _ _ _ q442
     (@Oom.fuse_cancel _ _ _ q725 q436 q442 q768 q717 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 19))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q734 q736) :) :);
     (Oom.pivot _ _ (fun (q735 : Oom.Miss false q718) => q716 q735) q774 :)
   have q777 := Oom.eq_le _ _ (Nat.card_prod Bool (Unit ⊕ Fin q4))
   have q778 := Oom.fuse_right _ _ _ _ _ _ q56 q68 (Int.ofNat 20000) (Int.negSucc 19999) rfl
   let q779 := Nat.card (Unit ⊕ Fin q4)
   let q780 := Oom.L (Nat.card Bool * q779)
   have q781 := Oom.fuse_left _ _ _ _ _ _ q778 q780 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q782 := Oom.fuse_cancel _ _ _ _ _ _ q781 q717 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q783 := Oom.fuse_both _ _ _ _ _ _ q782 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   let q785 := Oom.L q779
   have q787 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card Bool * q779))
   have q789 := fun (q784 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q780 (Oom.dot (Int.ofNat 1) q785 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ))))) (q786 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q780 Oom.dotZ))) => And.left q787 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q780 _ _ _ (@Oom.Order.step _ _ _ q785 _ _ rfl) rfl) q784) q786
   have q790 := Oom.fuse_left _ _ _ _ _ _ q778 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q791 := Oom.fuse_left _ _ _ _ _ _ q790 q785 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q792 := Oom.fuse_cancel _ _ _ _ _ _ q791 q780 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q793 := Oom.fuse_both _ _ _ _ _ _ q792 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q794 := Oom.fuse_cancel _ _ _ _ _ _ q62 q68 (Int.negSucc 19999) (Int.ofNat 20000) rfl
   have q795 := Oom.fuse_left _ _ _ _ _ _ q794 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q796 := Oom.fuse_cancel _ _ _ _ _ _ q795 q785 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q797 := Oom.fuse_both _ _ _ _ _ _ q796 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q798 := Oom.fuse_cancel _ _ _ _ _ _ q62 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q799 := Oom.fuse_both _ _ _ _ _ _ q798 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q800 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ Oom.card_bool)
   have q801 := Oom.fuse_left _ _ _ _ _ _ q56 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q802 := Oom.fuse_cancel _ _ _ _ _ _ q801 (Oom.L (Nat.card Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q803 := Oom.fuse_both _ _ _ _ _ _ q802 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q804 := Oom.fuse_cancel _ _ _ _ _ _ q62 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q805 := Oom.fuse_both _ _ _ _ _ _ q804 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q806 := Oom.fuse_pos _ _ _ _ _ _ q805 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
   have q807 := Oom.fuse_neg _ _ _ _ _ _ q803 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q806
   have q808 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ q800 q807
   have q809 := Oom.fuse_pos _ _ _ _ _ _ q799 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q808)
   have q810 := @Nat.card_sum _ _ (@Finite.of_fintype Unit PUnit.fintype) (@Finite.of_fintype (Fin q4) (Fin.fintype q4))
   have q811 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.card Unit + Nat.card (Fin q4)))
   have q812 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20000)
   have q813 := Oom.fuse_left _ _ _ _ _ _ q812 q68 (Int.negSucc 19999) (Int.negSucc 0) rfl
   have q814 := Oom.fuse_cancel _ _ _ _ _ _ q813 (Oom.L (Nat.card Unit)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q815 := Oom.fuse_both _ _ _ _ _ _ q814 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q816 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
   have q817 := Oom.fuse_right _ _ _ _ _ _ q816 q37 (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q818 := Oom.fuse_cancel _ _ _ _ _ _ q817 q68 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q819 := Oom.fuse_both _ _ _ _ _ _ q818 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q820 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q87 q97)
   have q821 := Oom.fuse_pos _ _ _ _ _ _ q819 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ q39 _ (@Oom.fuse_both _ _ _ _ q38 _ (@Oom.fuse_cancel _ _ _ _ _ _ q816 q37 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
     (Int.negSucc 999999999999999999))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ q39 (Oom.FM.Forward.lift1 _ _ q55 q66))) q820
   have q822 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ Oom.card_unit)
   have q823 := Oom.fuse_left _ _ _ _ _ _ q56 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q824 := Oom.fuse_cancel _ _ _ _ _ _ q823 (Oom.L (Nat.card Unit)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q825 := Oom.fuse_both _ _ _ _ _ _ q824 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q826 := Oom.fuse_cancel _ _ _ _ _ _ q62 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q827 := Oom.fuse_both _ _ _ _ _ _ q826 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q828 := Oom.fuse_pos _ _ _ _ _ _ q827 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ q715)
   have q829 := Oom.fuse_neg _ _ _ _ _ _ q825 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q828
   have q830 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Unit)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q822 q829
   have q831 := Oom.fuse_pos _ _ _ _ _ _ q815 rfl rfl rfl true _ q821 (Oom.FM.Forward.toHolds _ _ q830)
   have q832 := Oom.fuse_left _ _ _ _ _ _ q778 (Oom.L (Nat.card Unit)) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q833 := Oom.L (Nat.card Unit + Nat.card (Fin q4))
   have q834 := Oom.fuse_cancel _ _ _ _ _ _ q832 q833 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q835 := Oom.fuse_both _ _ _ _ _ _ q834 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q836 := Oom.fuse_neg _ _ _ _ _ _ q835 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q831
   have q837 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q4))
   have q838 := Oom.eq_le q4 _ (@Eq.refl ℕ (c.r0 ^ shield 20000))
   have q839 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r0 ^ shield 20000)) _ (shield_eq 20000) (@Eq.refl Bool true)
   have q840 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20000)
   have q841 := Oom.fuse_right _ _ _ _ _ _ q840 q68 (Int.ofNat 20000) (Int.negSucc 0) rfl
   let q842 := Oom.L c.r0
   have q843 := Oom.fuse_left _ _ _ _ _ _ q841 q842 (Int.ofNat 20000) (Int.ofNat 1) rfl
   let q844 := Oom.L (c.r0 ^ shield 20000)
   have q845 := Oom.fuse_cancel _ _ _ _ _ _ q843 q844 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q846 := Oom.fuse_both _ _ _ _ _ _ q845 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q847 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
   have q848 := Oom.fuse_right _ _ _ _ _ _ q56 q68 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q849 := Oom.L (2 ^ c.R0)
   have q850 := Oom.fuse_left _ _ _ _ _ _ q848 q849 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q851 := Oom.fuse_cancel _ _ _ _ _ _ q850 q842 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q852 := Oom.fuse_both _ _ _ _ _ _ q851 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q853 := Oom.fuse_cancel _ _ _ _ _ _ q62 q68 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q854 := Oom.fuse_cancel _ _ _ _ _ _ q853 q849 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q855 := Oom.fuse_both _ _ _ _ _ _ q854 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q856 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q849 (Oom.dot (Int.ofNat 1) q68 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R0)))
   have q857 := Oom.fuse_pos _ _ _ _ _ _ q855 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q856
   have q858 := Oom.fuse_neg _ _ _ _ _ _ q852 rfl rfl rfl false false q857
   let q859 := Oom.dot (Int.ofNat 1) q849 Oom.dotZ
   have q860 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q842 q859))) _ q847 q858
   have q861 := Oom.fuse_cancel _ _ _ _ _ _ q853 q842 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q862 := Oom.fuse_both _ _ _ _ _ _ q861 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q863 := Oom.fuse_pos _ _ _ _ _ _ q862 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q860)
   have q864 := Oom.fuse_neg _ _ _ _ _ _ q846 rfl rfl rfl false false q863
   have q865 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000) (Int.ofNat 1)
   have q866 := Oom.fuse_right _ _ _ _ _ _ q865 q37 (Int.negSucc 999999999999999999) (Int.negSucc 19999999999999999999999) rfl
   have q867 := Oom.fuse_cancel _ _ _ _ _ _ q866 q68 (Int.negSucc 19999) (Int.ofNat 1) rfl
   have q868 := Oom.fuse_both _ _ _ _ _ _ q867 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q869 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q55 q66)
   have q870 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000000000000000000000) (Int.ofNat 20000000000000000000000000000000000000001)
   have q871 := Oom.fuse_cancel _ _ _ _ _ _ q870 q37 (Int.negSucc 19999999999999999999999) (Int.ofNat 1) rfl
   have q872 := Oom.fuse_both _ _ _ _ _ _ q871 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q873 := Oom.fuse_pos _ _ _ _ _ _ q872 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q869
   have q874 := Oom.fuse_pos _ _ _ _ _ _ q868 rfl rfl rfl true _ q873 q820
   have q875 := Oom.fuse_cancel _ _ _ _ _ _ q778 q844 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q876 := Oom.fuse_both _ _ _ _ _ _ q875 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q877 := Oom.fuse_neg _ _ _ _ _ _ q876 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q874
   have q878 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q844 (Oom.dot (Int.ofNat 20000) q842 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q844 Oom.dotZ))) _ q839 q864 q877
   have q879 := Oom.fuse_cancel _ _ _ _ _ _ q794 q844 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q880 := Oom.fuse_both _ _ _ _ _ _ q879 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q881 := Oom.fuse_pos _ _ _ _ _ _ q880 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q878)
   have q882 := Oom.fuse_left _ _ _ _ _ _ q778 q844 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q883 := Oom.fuse_cancel _ _ _ _ _ _ q882 (Oom.L q4) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q884 := Oom.fuse_both _ _ _ _ _ _ q883 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q885 := Oom.fuse_neg _ _ _ _ _ _ q884 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q881
   have q886 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q4) (Oom.dot (Int.ofNat 1) q844 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q838) q885
   have q887 := Oom.fuse_cancel _ _ _ _ _ _ q794 (Oom.L q4) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q888 := Oom.fuse_both _ _ _ _ _ _ q887 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q889 := Oom.fuse_pos _ _ _ _ _ _ q888 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q886)
   have q890 := Oom.fuse_left _ _ _ _ _ _ q778 (Oom.L q4) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q891 := Oom.L (Nat.card (Fin q4))
   have q892 := Oom.fuse_cancel _ _ _ _ _ _ q890 q891 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q893 := Oom.fuse_both _ _ _ _ _ _ q892 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q894 := Oom.fuse_neg _ _ _ _ _ _ q893 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q889
   have q895 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q891 (Oom.dot (Int.ofNat 1) (Oom.L q4) Oom.dotZ)))) _ q837 q894
   have q896 := Oom.fuse_cancel _ _ _ _ _ _ q794 q891 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q897 := Oom.fuse_both _ _ _ _ _ _ q896 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q898 := Oom.fuse_pos _ _ _ _ _ _ q897 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q895)
   have q899 := Oom.fuse_left _ _ _ _ _ _ q778 q891 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q900 := Oom.fuse_cancel _ _ _ _ _ _ q899 q833 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q901 := Oom.fuse_both _ _ _ _ _ _ q900 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q902 := Oom.fuse_neg _ _ _ _ _ _ q901 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q898
   have q903 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q833 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Unit)) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q833 (Oom.dot (Int.ofNat 1) q891 Oom.dotZ)))) _ (And.left q811) q836 q902
   have q904 := Oom.fuse_cancel _ _ _ _ _ _ q794 q833 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q905 := Oom.fuse_both _ _ _ _ _ _ q904 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q906 := Oom.fuse_pos _ _ _ _ _ _ q905 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q903)
   have q907 := Oom.fuse_left _ _ _ _ _ _ q778 q833 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q908 := Oom.fuse_cancel _ _ _ _ _ _ q907 q785 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q909 := Oom.fuse_both _ _ _ _ _ _ q908 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q910 := Oom.fuse_neg _ _ _ _ _ _ q909 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q906
   have q911 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q785 (Oom.dot (Int.ofNat 1) q833 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q810)) q910
   have q912 := Oom.fuse_pos _ _ _ _ _ _ q797 rfl rfl rfl true _ q809 (Oom.FM.Forward.toHolds _ _ q911)
   have q913 := Oom.fuse_neg _ _ _ _ _ _ q793 rfl rfl rfl false false q912
   have q914 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000000000000000000000) (Int.ofNat 20000000000000000000000000000000000000003)
   have q915 := Oom.fuse_cancel _ _ _ _ _ _ q914 q37 (Int.negSucc 19999999999999999999999) (Int.ofNat 1) rfl
   have q916 := Oom.fuse_both _ _ _ _ _ _ q915 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q917 := Oom.fuse_pos _ _ _ _ _ _ q916 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q869
   have q918 := Oom.fuse_both _ _ _ _ _ _ q867 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
   have q919 := Oom.fuse_pos _ _ _ _ _ _ q918 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q917 q820
   have q920 := Oom.fuse_cancel _ _ _ _ _ _ q778 q780 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q921 := Oom.fuse_both _ _ _ _ _ _ q920 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) rfl
   have q922 := Oom.fuse_neg _ _ _ _ _ _ q921 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q919
   have q923 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q789 q913 q922)
   have q924 := Oom.fuse_cancel _ _ _ _ _ _ q794 q780 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q925 := Oom.fuse_both _ _ _ _ _ _ q924 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q926 := Oom.fuse_pos _ _ _ _ _ _ q925 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q923
   have q927 := Oom.fuse_neg _ _ _ _ _ _ q783 rfl rfl rfl false false q926
   have q928 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q717 (Oom.dot (Int.ofNat 1) q780 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q777) q927
   let q930 := Oom.L (Nat.card (Fin f.b))
   let q931 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q930 q22)
   let q933 := Oom.dot (Int.ofNat 1) q930 q721
   let q934 := Oom.dot (Int.ofNat 1) Oom.dotU q933
   let q935 := Oom.dot (Int.ofNat 1002) q68 q25
   let q936 := Oom.dot (Int.negSucc 99999) q99 q935
   let q937 := Oom.dot (Int.negSucc 99998) q99 q935
   have q949 := Oom.fuse_cancel _ _ _ _ _ _ q62 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q950 := Oom.fuse_left _ _ _ _ _ _ q949 q99 (Int.negSucc 99999) (Int.negSucc 99999) rfl
   have q951 := Oom.fuse_left _ _ _ _ _ _ q950 q154 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q952 := Oom.fuse_left _ _ _ _ _ _ q951 q541 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q953 := Oom.fuse_left _ _ _ _ _ _ q952 q717 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q954 := Oom.fuse_cancel _ _ _ _ _ _ q953 q930 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q955 := Oom.fuse_both _ _ _ _ _ _ q954 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q957 := Oom.fuse_left _ _ _ _ _ _ q949 q68 (Int.ofNat 1002) (Int.ofNat 1002) rfl
   have q958 := Oom.fuse_left _ _ _ _ _ _ q957 q99 (Int.negSucc 99999) (Int.negSucc 99999) rfl
   have q959 := Oom.fuse_left _ _ _ _ _ _ q958 q717 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q960 := Oom.fuse_cancel _ _ _ _ _ _ q959 q930 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q961 := Oom.fuse_both _ _ _ _ _ _ q960 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q963 := Oom.fuse_left _ _ _ _ _ _ q958 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q964 := Oom.fuse_left _ _ _ _ _ _ q963 q717 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q965 := Oom.fuse_cancel _ _ _ _ _ _ q964 q930 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q966 := Oom.fuse_both _ _ _ _ _ _ q965 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
   have q968 := Oom.fuse_left _ _ _ _ _ _ q958 q669 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q969 := Oom.fuse_left _ _ _ _ _ _ q968 q717 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q970 := Oom.fuse_cancel _ _ _ _ _ _ q969 q930 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q971 := Oom.fuse_both _ _ _ _ _ _ q970 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
   have q973 := Oom.fuse_left _ _ _ _ _ _ q957 q99 (Int.negSucc 99998) (Int.negSucc 99998) rfl
   have q974 := Oom.fuse_left _ _ _ _ _ _ q973 q644 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q975 := Oom.fuse_left _ _ _ _ _ _ q974 q717 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q976 := Oom.fuse_cancel _ _ _ _ _ _ q975 q930 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q977 := Oom.fuse_both _ _ _ _ _ _ q976 Oom.dotU (Int.ofNat 24) (Int.ofNat 0) (Int.ofNat 24) rfl
   have q979 := Oom.fuse_left _ _ _ _ _ _ q973 q717 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q980 := Oom.fuse_cancel _ _ _ _ _ _ q979 q930 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q981 := Oom.fuse_both _ _ _ _ _ _ q980 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q986 := fun (q929 : Oom.Miss false q931 → False) (q932 : Oom.Miss true q546 → Oom.Miss true q720 → Oom.Miss true q722 → Oom.Miss true q934 → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.ofNat 1) q930 (Oom.dot
     (Int.ofNat 1) q717 q936))) → Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.ofNat 1) q930 (Oom.dot (Int.ofNat 1) q717 (Oom.dot (Int.ofNat 1) (Oom.L 1) q936)))) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot
     (Int.ofNat 1) q930 (Oom.dot (Int.ofNat 1) q717 (Oom.dot (Int.ofNat 1) q669 q936)))) → Oom.Miss true (Oom.dot (Int.ofNat 24) Oom.dotU (Oom.dot (Int.ofNat 1) q930 (Oom.dot (Int.ofNat 1) q717 (Oom.dot
     (Int.ofNat 1) q644 q937)))) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.ofNat 1) q930 (Oom.dot (Int.ofNat 1) q717 q937))) → False) (q938 : Oom.Miss true q546) (q939 : Oom.Miss true q720) (q940 : Oom.Miss true q722)
     (q941 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q717 (Oom.dot (Int.negSucc 0) q541 (Oom.dot (Int.negSucc 103) q154 (Oom.dot (Int.negSucc 99999) q99 Oom.dotZ)))))) (q942 : Oom.Miss true (Oom.dot
     (Int.ofNat 7) Oom.dotU (Oom.dot (Int.ofNat 1) q717 q724))) (q943 : Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.ofNat 1) q717 (Oom.dot (Int.ofNat 1) (Oom.L 1) q724)))) (q944 : Oom.Miss true (Oom.dot
     (Int.ofNat 19) Oom.dotU (Oom.dot (Int.ofNat 1) q717 (Oom.dot (Int.ofNat 1) q669 q724)))) (q945 : Oom.Miss true (Oom.dot (Int.ofNat 24) Oom.dotU (Oom.dot (Int.ofNat 1) q717 (Oom.dot (Int.ofNat 1) q644 q725)))) (q946 : Oom.Miss true
     (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.ofNat 1) q717 q725))) => have q984 := (fun (q948 : Oom.Holds false q931) => have q956 := (Oom.fuse_pos _ _ _ _ _ _ q955 rfl rfl rfl true _ q941 q948 :);
     have q962 := (Oom.fuse_pos _ _ _ _ _ _ q961 rfl rfl rfl true _ q942 q948 :); have q967 := (Oom.fuse_pos _ _ _ _ _ _ q966 rfl rfl rfl true _ q943 q948 :); have q972 := (Oom.fuse_pos _ _ _ _ _ _ q971 rfl rfl rfl true _ q944 q948 :);
     have q978 := (Oom.fuse_pos _ _ _ _ _ _ q977 rfl rfl rfl true _ q945 q948 :); have q982 := (Oom.fuse_pos _ _ _ _ _ _ q981 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q946 q948 :);
     (q932 q938 q939 q940 q956 q962 q967 q972 q978 q982 :) :); (Oom.pivot _ _ (fun (q947 : Oom.Miss false q931) => q929 q947) q984 :)
   have q987 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin f.b))
   have q988 := Oom.fuse_right _ _ _ _ _ _ q56 q21 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q989 := Oom.L f.b
   have q990 := Oom.fuse_left _ _ _ _ _ _ q988 q989 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q991 := Oom.fuse_cancel _ _ _ _ _ _ q990 q930 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q992 := Oom.fuse_both _ _ _ _ _ _ q991 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q993 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.b_eq c f))
   have q994 := Oom.fuse_left _ _ _ _ _ _ q988 q291 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q995 := Oom.L (2 ^ f.d)
   have q996 := Oom.fuse_cancel _ _ _ _ _ _ q994 q995 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q997 := Oom.fuse_both _ _ _ _ _ _ q996 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q998 := Oom.fuse_cancel _ _ _ _ _ _ q949 q291 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q999 := Oom.fuse_both _ _ _ _ _ _ q998 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1000 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q291 q22)) q307
   have q1001 := Oom.fuse_pos _ _ _ _ _ _ q999 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1000
   have q1002 := Oom.fuse_neg _ _ _ _ _ _ q997 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1001
   have q1003 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q995 (Oom.dot (Int.ofNat 1) q291 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ f.d))) q1002
   have q1004 := Oom.fuse_cancel _ _ _ _ _ _ q949 q995 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1005 := Oom.fuse_both _ _ _ _ _ _ q1004 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1006 := Oom.fuse_pos _ _ _ _ _ _ q1005 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1003)
   have q1007 := Oom.fuse_left _ _ _ _ _ _ q988 q995 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1008 := Oom.fuse_cancel _ _ _ _ _ _ q1007 q989 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1009 := Oom.fuse_both _ _ _ _ _ _ q1008 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1010 := Oom.fuse_neg _ _ _ _ _ _ q1009 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1006
   have q1011 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q989 (Oom.dot (Int.ofNat 1) q995 Oom.dotZ)))) _ q993 q1010
   have q1012 := Oom.fuse_cancel _ _ _ _ _ _ q949 q989 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1013 := Oom.fuse_both _ _ _ _ _ _ q1012 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1014 := Oom.fuse_pos _ _ _ _ _ _ q1013 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1011)
   have q1015 := Oom.fuse_neg _ _ _ _ _ _ q992 rfl rfl rfl false false q1014
   have q1016 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q930 (Oom.dot (Int.ofNat 1) q989 Oom.dotZ)))) _ q987 q1015
   let q1018 := Nat.card ((Fin q10 × q9.Site) × Fin (spool f))
   let q1019 := Oom.L q1018
   let q1020 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1019 (Oom.dot (Int.ofNat 1) q541 (Oom.dot (Int.ofNat 104) q154 q723)))
   let q1022 := Oom.dot (Int.ofNat 1) q1019 q933
   let q1023 := Oom.dot (Int.ofNat 1) q1019 (Oom.dot (Int.ofNat 1) q930 (Oom.dot (Int.ofNat 1) q717 (Oom.dot (Int.ofNat 1) (Oom.L 1) q545)))
   let q1024 := Oom.dot (Int.ofNat 1) q1019 (Oom.dot (Int.ofNat 1) q930 (Oom.dot (Int.ofNat 1) q717 (Oom.dot (Int.ofNat 1) q669 q545)))
   let q1025 := Oom.dot (Int.negSucc 0) q541 (Oom.dot (Int.negSucc 103) q154 (Oom.dot (Int.negSucc 99998) q99 q25))
   let q1026 := Oom.dot (Int.ofNat 1) q1019 (Oom.dot (Int.ofNat 1) q930 (Oom.dot (Int.ofNat 1) q717 (Oom.dot (Int.ofNat 1) q644 q1025)))
   let q1027 := Oom.dot (Int.ofNat 1) q1019 (Oom.dot (Int.ofNat 1) q930 (Oom.dot (Int.ofNat 1) q717 q1025))
   have q1040 := Oom.fuse_right _ _ _ _ _ _ q560 q68 (Int.ofNat 1002) (Int.ofNat 1002) rfl
   have q1041 := Oom.fuse_left _ _ _ _ _ _ q1040 q99 (Int.negSucc 99999) (Int.negSucc 99999) rfl
   have q1042 := Oom.fuse_cancel _ _ _ _ _ _ q1041 q154 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1043 := Oom.fuse_cancel _ _ _ _ _ _ q1042 q541 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1044 := Oom.fuse_left _ _ _ _ _ _ q1043 q717 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1045 := Oom.fuse_left _ _ _ _ _ _ q1044 q930 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1046 := Oom.fuse_cancel _ _ _ _ _ _ q1045 q1019 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1047 := Oom.fuse_both _ _ _ _ _ _ q1046 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
   have q1049 := Oom.fuse_left _ _ _ _ _ _ q1043 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1050 := Oom.fuse_left _ _ _ _ _ _ q1049 q717 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1051 := Oom.fuse_left _ _ _ _ _ _ q1050 q930 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1052 := Oom.fuse_cancel _ _ _ _ _ _ q1051 q1019 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1053 := Oom.fuse_both _ _ _ _ _ _ q1052 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) rfl
   have q1055 := Oom.fuse_left _ _ _ _ _ _ q1043 q669 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1056 := Oom.fuse_left _ _ _ _ _ _ q1055 q717 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1057 := Oom.fuse_left _ _ _ _ _ _ q1056 q930 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1058 := Oom.fuse_cancel _ _ _ _ _ _ q1057 q1019 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1059 := Oom.fuse_both _ _ _ _ _ _ q1058 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) rfl
   have q1061 := Oom.fuse_left _ _ _ _ _ _ q1040 q99 (Int.negSucc 99998) (Int.negSucc 99998) rfl
   have q1062 := Oom.fuse_cancel _ _ _ _ _ _ q1061 q154 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1063 := Oom.fuse_cancel _ _ _ _ _ _ q1062 q541 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1064 := Oom.fuse_left _ _ _ _ _ _ q1063 q644 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1065 := Oom.fuse_left _ _ _ _ _ _ q1064 q717 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1066 := Oom.fuse_left _ _ _ _ _ _ q1065 q930 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1067 := Oom.fuse_cancel _ _ _ _ _ _ q1066 q1019 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1068 := Oom.fuse_both _ _ _ _ _ _ q1067 Oom.dotU (Int.ofNat 24) (Int.ofNat 0) (Int.ofNat 24) rfl
   have q1070 := Oom.fuse_left _ _ _ _ _ _ q1063 q717 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1071 := Oom.fuse_left _ _ _ _ _ _ q1070 q930 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1072 := Oom.fuse_cancel _ _ _ _ _ _ q1071 q1019 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1073 := Oom.fuse_both _ _ _ _ _ _ q1072 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q1077 := fun (q1017 : Oom.Miss false q1020 → False) (q1021 : Oom.Miss true q546 → Oom.Miss true q720 → Oom.Miss true q722 → Oom.Miss true q934 → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q1022) → Oom.Miss true (Oom.dot
     (Int.ofNat 8) Oom.dotU q1023) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU q1024) → Oom.Miss true (Oom.dot (Int.ofNat 24) Oom.dotU q1026) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q1027) → False) (q1028 : Oom.Miss true q546)
     (q1029 : Oom.Miss true q720) (q1030 : Oom.Miss true q722) (q1031 : Oom.Miss true q934) (q1032 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.ofNat 1) q930 (Oom.dot (Int.ofNat 1) q717 q936)))) (q1033 : Oom.Miss true
     (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.ofNat 1) q930 (Oom.dot (Int.ofNat 1) q717 (Oom.dot (Int.ofNat 1) (Oom.L 1) q936))))) (q1034 : Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.ofNat 1) q930 (Oom.dot
     (Int.ofNat 1) q717 (Oom.dot (Int.ofNat 1) q669 q936))))) (q1035 : Oom.Miss true (Oom.dot (Int.ofNat 24) Oom.dotU (Oom.dot (Int.ofNat 1) q930 (Oom.dot (Int.ofNat 1) q717 (Oom.dot (Int.ofNat 1) q644 q937))))) (q1036 : Oom.Miss true
     (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.ofNat 1) q930 (Oom.dot (Int.ofNat 1) q717 q937)))) => have q1038 := (fun (q1037 : Oom.Miss false q1020) => q1017 q1037 :); have q1076 := (fun (q1039 : Oom.Holds false q1020) =>
     have q1048 := (Oom.fuse_pos _ _ _ _ _ _ q1047 rfl rfl rfl true _ q1032 q1039 :); have q1054 := (Oom.fuse_pos _ _ _ _ _ _ q1053 rfl rfl rfl true _ q1033 q1039 :);
     have q1060 := (Oom.fuse_pos _ _ _ _ _ _ q1059 rfl rfl rfl true _ q1034 q1039 :); have q1069 := (Oom.fuse_pos _ _ _ _ _ _ q1068 rfl rfl rfl true _ q1035 q1039 :);
     have q1074 := (Oom.fuse_pos _ _ _ _ _ _ q1073 rfl rfl rfl true _ q1036 q1039 :); (q1021 q1028 q1029 q1030 q1031 q1048 q1054 q1060 q1069 q1074 :) :); (Oom.pivot _ _ q1038 q1076 :)
   have q1078 := Oom.fuse_right _ _ _ _ _ _ q56 q68 (Int.ofNat 1002) (Int.negSucc 1001) rfl
   have q1079 := Oom.fuse_right _ _ _ _ _ _ q1078 q154 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q1080 := Oom.fuse_right _ _ _ _ _ _ q1079 q541 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q1081 := Nat.card (Fin q10 × q9.Site)
   let q1082 := Oom.L (q1081 * Nat.card (Fin (spool f)))
   have q1083 := Oom.fuse_left _ _ _ _ _ _ q1080 q1082 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1084 := Oom.fuse_cancel _ _ _ _ _ _ q1083 q1019 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1085 := Oom.fuse_both _ _ _ _ _ _ q1084 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1086 := Oom.fuse_cancel _ _ _ _ _ _ q62 q68 (Int.negSucc 1001) (Int.ofNat 1002) rfl
   have q1087 := Oom.fuse_cancel _ _ _ _ _ _ q1086 q154 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1088 := Oom.fuse_cancel _ _ _ _ _ _ q1087 q541 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1089 := Oom.fuse_cancel _ _ _ _ _ _ q1088 q1082 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1090 := Oom.fuse_both _ _ _ _ _ _ q1089 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q1092 := Oom.L (Nat.card (Fin (spool f)))
   let q1093 := Oom.L q1081
   have q1096 := fun (q1091 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1082 (Oom.dot (Int.ofNat 1) q1092 (Oom.dot (Int.ofNat 1) q1093 Oom.dotZ))))) (q1094 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1082 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q1081 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1082 _ _ _ (@Oom.Order.step _ _ q1093 q1092 _ _ rfl) rfl) q1091) q1094
   have q1097 := Oom.fuse_left _ _ _ _ _ _ q1080 q1093 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1098 := Oom.fuse_left _ _ _ _ _ _ q1097 q1092 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1099 := Oom.fuse_cancel _ _ _ _ _ _ q1098 q1082 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1100 := Oom.fuse_both _ _ _ _ _ _ q1099 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1101 := Oom.fuse_both _ _ _ _ _ _ q62 q68 (Int.negSucc 1001) (Int.ofNat 1000) (Int.negSucc 1) rfl
   have q1102 := Oom.fuse_cancel _ _ _ _ _ _ q1101 q154 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1103 := Oom.fuse_cancel _ _ _ _ _ _ q1102 q541 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1104 := Oom.fuse_left _ _ _ _ _ _ q1103 q1093 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1105 := Oom.fuse_cancel _ _ _ _ _ _ q1104 q1092 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1106 := Oom.fuse_both _ _ _ _ _ _ q1105 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1107 := Oom.fuse_right _ _ _ _ _ _ q56 q68 (Int.ofNat 2) (Int.negSucc 1) rfl
   let q1108 := Nat.card (Fin q10)
   let q1109 := Nat.card q9.Site
   let q1110 := Oom.L (q1108 * q1109)
   have q1111 := Oom.fuse_left _ _ _ _ _ _ q1107 q1110 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1112 := Oom.fuse_cancel _ _ _ _ _ _ q1111 q1093 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1113 := Oom.fuse_both _ _ _ _ _ _ q1112 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q1115 := Oom.L q1109
   let q1116 := Oom.L q1108
   have q1119 := fun (q1114 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1110 (Oom.dot (Int.ofNat 1) q1115 (Oom.dot (Int.ofNat 1) q1116 Oom.dotZ))))) (q1117 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1110 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q1108 q1109 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1110 _ _ _ (@Oom.Order.step _ _ q1116 q1115 _ _ rfl) rfl) q1114) q1117
   have q1120 := Oom.fuse_left _ _ _ _ _ _ q1107 q1116 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1121 := Oom.fuse_left _ _ _ _ _ _ q1120 q1115 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1122 := Oom.fuse_cancel _ _ _ _ _ _ q1121 q1110 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1123 := Oom.fuse_both _ _ _ _ _ _ q1122 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1124 := Oom.fuse_both _ _ _ _ _ _ q62 q68 (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1125 := Oom.fuse_left _ _ _ _ _ _ q1124 q1116 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1126 := Oom.fuse_cancel _ _ _ _ _ _ q1125 q1115 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1127 := Oom.fuse_both _ _ _ _ _ _ q1126 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1128 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q10))
   have q1129 := Oom.fuse_left _ _ _ _ _ _ q848 q842 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1130 := Oom.L q8.P
   have q1131 := Oom.fuse_cancel _ _ _ _ _ _ q1129 q1130 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1132 := Oom.fuse_both _ _ _ _ _ _ q1131 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1133 := Oom.fuse_neg _ _ _ _ _ _ q1132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q863
   have q1134 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1130 (Oom.dot (Int.ofNat 1) q842 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@P_upper c g)) q1133
   have q1135 := Oom.fuse_cancel _ _ _ _ _ _ q853 q1130 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1136 := Oom.fuse_both _ _ _ _ _ _ q1135 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1137 := Oom.fuse_pos _ _ _ _ _ _ q1136 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1134)
   have q1138 := Oom.fuse_left _ _ _ _ _ _ q848 q1130 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1139 := Oom.L q10
   have q1140 := Oom.fuse_cancel _ _ _ _ _ _ q1138 q1139 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1141 := Oom.fuse_both _ _ _ _ _ _ q1140 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1142 := Oom.fuse_neg _ _ _ _ _ _ q1141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1137
   have q1143 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1139 (Oom.dot (Int.ofNat 1) q1130 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Base.P_m c.k c.M q8)) q1142
   have q1144 := Oom.fuse_cancel _ _ _ _ _ _ q853 q1139 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1145 := Oom.fuse_both _ _ _ _ _ _ q1144 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1146 := Oom.fuse_pos _ _ _ _ _ _ q1145 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1143)
   have q1147 := Oom.fuse_left _ _ _ _ _ _ q848 q1139 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1148 := Oom.fuse_cancel _ _ _ _ _ _ q1147 q1116 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1149 := Oom.fuse_both _ _ _ _ _ _ q1148 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1150 := Oom.fuse_neg _ _ _ _ _ _ q1149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1146
   have q1151 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1116 (Oom.dot (Int.ofNat 1) q1139 Oom.dotZ)))) _ q1128 q1150
   have q1152 := Oom.fuse_cancel _ _ _ _ _ _ q853 q1116 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1153 := Oom.fuse_both _ _ _ _ _ _ q1152 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1154 := Oom.fuse_pos _ _ _ _ _ _ q1153 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1151)
   have q1155 := Oom.fuse_cancel _ _ _ _ _ _ q1138 q1115 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1156 := Oom.fuse_both _ _ _ _ _ _ q1155 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1157 := Oom.fuse_neg _ _ _ _ _ _ q1156 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1137
   have q1158 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1115 (Oom.dot (Int.ofNat 1) q1130 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Base.P_site c.k c.M q8)) q1157
   have q1159 := Oom.fuse_pos _ _ _ _ _ _ q1127 rfl rfl rfl true _ q1154 (Oom.FM.Forward.toHolds _ _ q1158)
   have q1160 := Oom.fuse_neg _ _ _ _ _ _ q1123 rfl rfl rfl false false q1159
   have q1161 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
   have q1162 := Oom.fuse_right _ _ _ _ _ _ q1161 q37 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999) rfl
   have q1163 := Oom.fuse_cancel _ _ _ _ _ _ q1162 q68 (Int.negSucc 1) (Int.ofNat 1) rfl
   have q1164 := Oom.fuse_both _ _ _ _ _ _ q1163 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1165 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000) (Int.ofNat 2000000000000000000000000000000000001)
   have q1166 := Oom.fuse_cancel _ _ _ _ _ _ q1165 q37 (Int.negSucc 1999999999999999999) (Int.ofNat 1) rfl
   have q1167 := Oom.fuse_both _ _ _ _ _ _ q1166 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q1168 := Oom.fuse_pos _ _ _ _ _ _ q1167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q869
   have q1169 := Oom.fuse_pos _ _ _ _ _ _ q1164 rfl rfl rfl true _ q1168 q820
   have q1170 := Oom.fuse_cancel _ _ _ _ _ _ q1107 q1110 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1171 := Oom.fuse_both _ _ _ _ _ _ q1170 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1172 := Oom.fuse_neg _ _ _ _ _ _ q1171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1169
   have q1173 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1119 q1160 q1172)
   have q1174 := Oom.fuse_cancel _ _ _ _ _ _ q62 q68 (Int.negSucc 1) (Int.ofNat 2) rfl
   have q1175 := Oom.fuse_cancel _ _ _ _ _ _ q1174 q1110 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1176 := Oom.fuse_both _ _ _ _ _ _ q1175 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1177 := Oom.fuse_pos _ _ _ _ _ _ q1176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1173
   have q1178 := Oom.fuse_neg _ _ _ _ _ _ q1113 rfl rfl rfl false false q1177
   have q1179 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1093 (Oom.dot (Int.ofNat 1) q1110 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1081 _ (@Oom.eq_le q1081 _ (@Nat.card_prod _ _))) q1178
   have q1180 := Oom.fuse_cancel _ _ _ _ _ _ q1174 q1093 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1181 := Oom.fuse_both _ _ _ _ _ _ q1180 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1182 := Oom.fuse_pos _ _ _ _ _ _ q1181 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1179)
   have q1183 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin (spool f)))
   have q1184 := Oom.fuse_right _ _ _ _ _ _ q56 q68 (Int.ofNat 1000) (Int.negSucc 999) rfl
   have q1185 := Oom.fuse_right _ _ _ _ _ _ q1184 q154 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q1186 := Oom.fuse_right _ _ _ _ _ _ q1185 q541 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1187 := Oom.fuse_left _ _ _ _ _ _ q1186 (Oom.L (spool f)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1188 := Oom.fuse_cancel _ _ _ _ _ _ q1187 q1092 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1189 := Oom.fuse_both _ _ _ _ _ _ q1188 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1190 := Oom.fuse_cancel _ _ _ _ _ _ q62 q68 (Int.negSucc 999) (Int.ofNat 1000) rfl
   have q1191 := Oom.fuse_cancel _ _ _ _ _ _ q1190 q154 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1192 := Oom.fuse_cancel _ _ _ _ _ _ q1191 q541 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1193 := Oom.fuse_cancel _ _ _ _ _ _ q1192 (Oom.L (spool f)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1194 := Oom.fuse_both _ _ _ _ _ _ q1193 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q1196 := c.r0 ^ shield 1000
   let q1197 := f.w * q1196
   let q1198 := Oom.L q1197
   let q1199 := Oom.L q1196
   let q1200 := Oom.L f.w
   have q1203 := fun (q1195 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1198 (Oom.dot (Int.ofNat 1) q1199 (Oom.dot (Int.ofNat 1) q1200 Oom.dotZ))))) (q1201 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1198 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1197)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1198 _ _ _ (@Oom.Order.step _ _ q1200 q1199 _ _ rfl) rfl) q1195) q1201
   have q1204 := Oom.fuse_left _ _ _ _ _ _ q1186 q1200 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1205 := Oom.fuse_left _ _ _ _ _ _ q1204 q1199 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1206 := Oom.fuse_cancel _ _ _ _ _ _ q1205 q1198 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1207 := Oom.fuse_both _ _ _ _ _ _ q1206 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1208 := Oom.fuse_left _ _ _ _ _ _ q1190 q154 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1209 := Oom.fuse_left _ _ _ _ _ _ q1208 q541 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1210 := Oom.fuse_left _ _ _ _ _ _ q1209 q1200 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1211 := Oom.fuse_cancel _ _ _ _ _ _ q1210 q1199 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1212 := Oom.fuse_both _ _ _ _ _ _ q1211 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1213 := Oom.fuse_cancel _ _ _ _ _ _ q62 q154 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1214 := Oom.fuse_cancel _ _ _ _ _ _ q1213 q541 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1215 := Oom.fuse_cancel _ _ _ _ _ _ q1214 q1200 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1216 := Oom.fuse_both _ _ _ _ _ _ q1215 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1217 := Oom.fuse_right _ _ _ _ _ _ q56 q154 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q1218 := Oom.fuse_right _ _ _ _ _ _ q1217 q541 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q1219 := c.s ^ shield 104
   let q1220 := f.d * q1219
   let q1221 := Oom.L q1220
   have q1222 := Oom.fuse_left _ _ _ _ _ _ q1218 q1221 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1223 := Oom.fuse_cancel _ _ _ _ _ _ q1222 q1200 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1224 := Oom.fuse_both _ _ _ _ _ _ q1223 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q1226 := Oom.L q1219
   let q1228 := Oom.dot (Int.negSucc 0) q1221 Oom.dotZ
   have q1230 := fun (q1225 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1221 (Oom.dot (Int.ofNat 1) q1226 (Oom.dot (Int.ofNat 1) q612 Oom.dotZ))))) (q1227 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU q1228)) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1220)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1221 _ _ _ (@Oom.Order.step _ _ q612 q1226 _ _ rfl) rfl) q1225) q1227
   have q1231 := Oom.fuse_left _ _ _ _ _ _ q1218 q612 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1232 := Oom.fuse_left _ _ _ _ _ _ q1231 q1226 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1233 := Oom.fuse_cancel _ _ _ _ _ _ q1232 q1221 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1234 := Oom.fuse_both _ _ _ _ _ _ q1233 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1235 := Oom.fuse_left _ _ _ _ _ _ q1213 q541 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1236 := Oom.fuse_left _ _ _ _ _ _ q1235 q612 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1237 := Oom.fuse_cancel _ _ _ _ _ _ q1236 q1226 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1238 := Oom.fuse_both _ _ _ _ _ _ q1237 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1239 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q1219) _ (shield_eq 104) (@Eq.refl Bool true)
   have q1240 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 104)
   have q1241 := Oom.fuse_right _ _ _ _ _ _ q1240 q154 (Int.ofNat 104) (Int.negSucc 0) rfl
   have q1242 := Oom.fuse_left _ _ _ _ _ _ q1241 q583 (Int.ofNat 104) (Int.ofNat 1) rfl
   have q1243 := Oom.fuse_cancel _ _ _ _ _ _ q1242 q1226 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1244 := Oom.fuse_both _ _ _ _ _ _ q1243 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1245 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
   have q1246 := Oom.fuse_right _ _ _ _ _ _ q56 q154 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1247 := Oom.fuse_left _ _ _ _ _ _ q1246 q598 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1248 := Oom.fuse_cancel _ _ _ _ _ _ q1247 q583 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1249 := Oom.fuse_both _ _ _ _ _ _ q1248 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1250 := Oom.fuse_cancel _ _ _ _ _ _ q62 q154 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1251 := Oom.fuse_cancel _ _ _ _ _ _ q1250 q598 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1252 := Oom.fuse_both _ _ _ _ _ _ q1251 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1253 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q598 (Oom.dot (Int.ofNat 1) q154 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S)))
   have q1254 := Oom.fuse_pos _ _ _ _ _ _ q1252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1253
   have q1255 := Oom.fuse_neg _ _ _ _ _ _ q1249 rfl rfl rfl false false q1254
   have q1256 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q583 (Oom.dot (Int.ofNat 1) q598 Oom.dotZ)))) _ q1245 q1255
   have q1257 := Oom.fuse_cancel _ _ _ _ _ _ q1250 q583 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1258 := Oom.fuse_both _ _ _ _ _ _ q1257 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1259 := Oom.fuse_pos _ _ _ _ _ _ q1258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1256)
   have q1260 := Oom.fuse_neg _ _ _ _ _ _ q1244 rfl rfl rfl false false q1259
   have q1261 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104) (Int.ofNat 1)
   have q1262 := Oom.fuse_right _ _ _ _ _ _ q1261 q99 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999) rfl
   have q1263 := Oom.fuse_cancel _ _ _ _ _ _ q1262 q154 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q1264 := Oom.fuse_both _ _ _ _ _ _ q1263 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1265 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000) (Int.ofNat 1)
   have q1266 := Oom.fuse_right _ _ _ _ _ _ q1265 q68 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
   have q1267 := Oom.fuse_cancel _ _ _ _ _ _ q1266 q99 (Int.negSucc 103999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1268 := Oom.fuse_both _ _ _ _ _ _ q1267 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1269 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q1270 := @Eq.refl ℤ (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999)
   have q1271 := Oom.fuse_right _ _ _ _ _ _ q1269 q37 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) q1270
   have q1272 := Oom.fuse_cancel _ _ _ _ _ _ q1271 q68 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1273 := Oom.fuse_both _ _ _ _ _ _ q1272 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1274 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q1275 := Oom.fuse_cancel _ _ _ _ _ _ q1274 q37 (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1276 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q1277 := Oom.fuse_both _ _ _ _ _ _ q1275 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1276
   have q1278 := Oom.fuse_pos _ _ _ _ _ _ q1277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q869
   have q1279 := Oom.fuse_pos _ _ _ _ _ _ q1273 rfl rfl rfl true _ q1278 q820
   have q1280 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q118 q152)
   have q1281 := Oom.fuse_pos _ _ _ _ _ _ q1268 rfl rfl rfl true _ q1279 q1280
   have q1282 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q173 q183)
   have q1283 := Oom.fuse_pos _ _ _ _ _ _ q1264 rfl rfl rfl true _ q1281 q1282
   have q1284 := Oom.fuse_cancel _ _ _ _ _ _ q1217 q1226 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1285 := Oom.fuse_both _ _ _ _ _ _ q1284 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1286 := Oom.fuse_neg _ _ _ _ _ _ q1285 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1283
   let q1287 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1226 Oom.dotZ)
   have q1288 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1226 (Oom.dot (Int.ofNat 104) q583 Oom.dotZ)))) (Oom.Miss false q1287) _ q1239 q1260 q1286
   have q1289 := Oom.fuse_pos _ _ _ _ _ _ q1238 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q635 q612 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ q641)) (Oom.FM.Forward.toHolds _ _ q1288)
   have q1290 := Oom.fuse_neg _ _ _ _ _ _ q1234 rfl rfl rfl false false q1289
   have q1291 := Oom.fuse_left _ _ _ _ _ _ q62 q154 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1292 := Oom.fuse_cancel _ _ _ _ _ _ q1291 q541 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1293 := Oom.fuse_both _ _ _ _ _ _ q1292 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1294 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor f.bits)
   have q1295 := Oom.fuse_pos _ _ _ _ _ _ q1293 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1283 q1294
   have q1296 := Oom.fuse_cancel _ _ _ _ _ _ q1218 q1221 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1297 := Oom.fuse_both _ _ _ _ _ _ q1296 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1298 := Oom.fuse_neg _ _ _ _ _ _ q1297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1295
   have q1299 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1230 q1290 q1298)
   have q1300 := Oom.fuse_cancel _ _ _ _ _ _ q1214 q1221 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1301 := Oom.fuse_both _ _ _ _ _ _ q1300 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1302 := Oom.fuse_pos _ _ _ _ _ _ q1301 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1299
   have q1303 := Oom.fuse_neg _ _ _ _ _ _ q1224 rfl rfl rfl false false q1302
   have q1304 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1200 (Oom.dot (Int.ofNat 1) q1221 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Focus.w_eq c f))) q1303
   have q1305 := Oom.fuse_pos _ _ _ _ _ _ q1216 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1304)
   have q1306 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q1196) _ (shield_eq 1000) (@Eq.refl Bool true)
   have q1307 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000)
   have q1308 := Oom.fuse_right _ _ _ _ _ _ q1307 q68 (Int.ofNat 1000) (Int.negSucc 0) rfl
   have q1309 := Oom.fuse_left _ _ _ _ _ _ q1308 q842 (Int.ofNat 1000) (Int.ofNat 1) rfl
   have q1310 := Oom.fuse_cancel _ _ _ _ _ _ q1309 q1199 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1311 := Oom.fuse_both _ _ _ _ _ _ q1310 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1312 := Oom.fuse_neg _ _ _ _ _ _ q1311 rfl rfl rfl false false q863
   have q1313 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000) (Int.ofNat 1)
   have q1314 := Oom.fuse_right _ _ _ _ _ _ q1313 q37 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999) rfl
   have q1315 := Oom.fuse_cancel _ _ _ _ _ _ q1314 q68 (Int.negSucc 999) (Int.ofNat 1) rfl
   have q1316 := Oom.fuse_both _ _ _ _ _ _ q1315 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1317 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000) (Int.ofNat 1000000000000000000000000000000000000001)
   have q1318 := Oom.fuse_cancel _ _ _ _ _ _ q1317 q37 (Int.negSucc 999999999999999999999) (Int.ofNat 1) rfl
   have q1319 := Oom.fuse_both _ _ _ _ _ _ q1318 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q1320 := Oom.fuse_pos _ _ _ _ _ _ q1319 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q869
   have q1321 := Oom.fuse_pos _ _ _ _ _ _ q1316 rfl rfl rfl true _ q1320 q820
   have q1322 := Oom.fuse_cancel _ _ _ _ _ _ q1184 q1199 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1323 := Oom.fuse_both _ _ _ _ _ _ q1322 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1324 := Oom.fuse_neg _ _ _ _ _ _ q1323 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1321
   have q1325 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1199 (Oom.dot (Int.ofNat 1000) q842 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1199 Oom.dotZ))) _ q1306 q1312 q1324
   have q1326 := Oom.fuse_pos _ _ _ _ _ _ q1212 rfl rfl rfl true _ q1305 (Oom.FM.Forward.toHolds _ _ q1325)
   have q1327 := Oom.fuse_neg _ _ _ _ _ _ q1207 rfl rfl rfl false false q1326
   have q1328 := Oom.fuse_left _ _ _ _ _ _ q62 q68 (Int.negSucc 999) (Int.negSucc 999) rfl
   have q1329 := Oom.fuse_left _ _ _ _ _ _ q1328 q154 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1330 := Oom.fuse_cancel _ _ _ _ _ _ q1329 q541 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1331 := Oom.fuse_both _ _ _ _ _ _ q1330 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1332 := Oom.fuse_left _ _ _ _ _ _ q1261 q68 (Int.negSucc 999) (Int.negSucc 999) rfl
   have q1333 := Oom.fuse_right _ _ _ _ _ _ q1332 q99 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999) rfl
   have q1334 := Oom.fuse_cancel _ _ _ _ _ _ q1333 q154 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q1335 := Oom.fuse_both _ _ _ _ _ _ q1334 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1336 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001000) (Int.ofNat 1)
   have q1337 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000999999999999999999999)
   have q1338 := Oom.fuse_right _ _ _ _ _ _ q1336 q37 (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000000999999999999999999999) q1337
   have q1339 := Oom.fuse_cancel _ _ _ _ _ _ q1338 q68 (Int.negSucc 104000000000000000000000000000000000000000000000000000999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1340 := Oom.fuse_both _ _ _ _ _ _ q1339 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1341 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001000000000000000000000) (Int.ofNat 104000000000000000000000000000000000000000000000000001000000000000000000000000000000000000001)
   have q1342 := Oom.fuse_cancel _ _ _ _ _ _ q1341 q37 (Int.negSucc 104000000000000000000000000000000000000000000000000000999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1343 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000)
   have q1344 := Oom.fuse_both _ _ _ _ _ _ q1342 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1343
   have q1345 := Oom.fuse_pos _ _ _ _ _ _ q1344 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q869
   have q1346 := Oom.fuse_pos _ _ _ _ _ _ q1340 rfl rfl rfl true _ q1345 q820
   have q1347 := Oom.fuse_both _ _ _ _ _ _ q1265 q68 (Int.negSucc 999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000000999) rfl
   have q1348 := Oom.fuse_cancel _ _ _ _ _ _ q1347 q99 (Int.negSucc 103999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1349 := Oom.fuse_both _ _ _ _ _ _ q1348 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1350 := Oom.fuse_pos _ _ _ _ _ _ q1349 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1346 q1280
   have q1351 := Oom.fuse_pos _ _ _ _ _ _ q1335 rfl rfl rfl true _ q1350 q1282
   have q1352 := Oom.fuse_pos _ _ _ _ _ _ q1331 rfl rfl rfl true _ q1351 q1294
   have q1353 := Oom.fuse_cancel _ _ _ _ _ _ q1186 q1198 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1354 := Oom.fuse_both _ _ _ _ _ _ q1353 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1355 := Oom.fuse_neg _ _ _ _ _ _ q1354 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1352
   have q1356 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1203 q1327 q1355)
   have q1357 := Oom.fuse_cancel _ _ _ _ _ _ q1192 q1198 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1358 := Oom.fuse_both _ _ _ _ _ _ q1357 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1359 := Oom.fuse_pos _ _ _ _ _ _ q1358 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1356
   have q1360 := Oom.fuse_left _ _ _ _ _ _ q1186 q1198 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1361 := Oom.fuse_cancel _ _ _ _ _ _ q1360 (Oom.L (spool f)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1362 := Oom.fuse_both _ _ _ _ _ _ q1361 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1363 := Oom.fuse_neg _ _ _ _ _ _ q1362 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1359
   have q1364 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (spool f)) (Oom.dot (Int.ofNat 1) q1198 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q1363
   have q1365 := Oom.fuse_pos _ _ _ _ _ _ q1194 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1364)
   have q1366 := Oom.fuse_neg _ _ _ _ _ _ q1189 rfl rfl rfl false false q1365
   have q1367 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1092 (Oom.dot (Int.ofNat 1) (Oom.L (spool f)) Oom.dotZ)))) _ q1183 q1366
   have q1368 := Oom.fuse_pos _ _ _ _ _ _ q1106 rfl rfl rfl true _ q1182 (Oom.FM.Forward.toHolds _ _ q1367)
   have q1369 := Oom.fuse_neg _ _ _ _ _ _ q1100 rfl rfl rfl false false q1368
   have q1370 := Oom.fuse_left _ _ _ _ _ _ q62 q68 (Int.negSucc 1001) (Int.negSucc 1001) rfl
   have q1371 := Oom.fuse_left _ _ _ _ _ _ q1370 q154 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1372 := Oom.fuse_cancel _ _ _ _ _ _ q1371 q541 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1373 := Oom.fuse_both _ _ _ _ _ _ q1372 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1374 := Oom.fuse_left _ _ _ _ _ _ q1261 q68 (Int.negSucc 1001) (Int.negSucc 1001) rfl
   have q1375 := Oom.fuse_right _ _ _ _ _ _ q1374 q99 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999) rfl
   have q1376 := Oom.fuse_cancel _ _ _ _ _ _ q1375 q154 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q1377 := Oom.fuse_both _ _ _ _ _ _ q1376 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1378 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001002) (Int.ofNat 1)
   have q1379 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000001001999999999999999999)
   have q1380 := Oom.fuse_right _ _ _ _ _ _ q1378 q37 (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000001001999999999999999999) q1379
   have q1381 := Oom.fuse_cancel _ _ _ _ _ _ q1380 q68 (Int.negSucc 104000000000000000000000000000000000000000000000000001001) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1382 := Oom.fuse_both _ _ _ _ _ _ q1381 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1383 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001002000000000000000000) (Int.ofNat 104000000000000000000000000000000000000000000000000001002000000000000000000000000000000000001)
   have q1384 := Oom.fuse_cancel _ _ _ _ _ _ q1383 q37 (Int.negSucc 104000000000000000000000000000000000000000000000000001001999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1385 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000)
   have q1386 := Oom.fuse_both _ _ _ _ _ _ q1384 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1385
   have q1387 := Oom.fuse_pos _ _ _ _ _ _ q1386 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q869
   have q1388 := Oom.fuse_pos _ _ _ _ _ _ q1382 rfl rfl rfl true _ q1387 q820
   have q1389 := Oom.fuse_both _ _ _ _ _ _ q1265 q68 (Int.negSucc 1001) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000001001) rfl
   have q1390 := Oom.fuse_cancel _ _ _ _ _ _ q1389 q99 (Int.negSucc 103999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1391 := Oom.fuse_both _ _ _ _ _ _ q1390 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1392 := Oom.fuse_pos _ _ _ _ _ _ q1391 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1388 q1280
   have q1393 := Oom.fuse_pos _ _ _ _ _ _ q1377 rfl rfl rfl true _ q1392 q1282
   have q1394 := Oom.fuse_pos _ _ _ _ _ _ q1373 rfl rfl rfl true _ q1393 q1294
   have q1395 := Oom.fuse_cancel _ _ _ _ _ _ q1080 q1082 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1396 := Oom.fuse_both _ _ _ _ _ _ q1395 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1397 := Oom.fuse_neg _ _ _ _ _ _ q1396 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1394
   have q1398 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1096 q1369 q1397)
   have q1399 := Oom.fuse_pos _ _ _ _ _ _ q1090 rfl rfl rfl true _ Oom.miss_zero q1398
   have q1400 := Oom.fuse_neg _ _ _ _ _ _ q1085 rfl rfl rfl false false q1399
   have q1401 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1019 (Oom.dot (Int.ofNat 1) q1082 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1018 _ (@Oom.eq_le q1018 _ (@Nat.card_prod _ _))) q1400
   let q1404 := Oom.dot (Int.ofNat 1) Oom.dotU q1022
   let q1405 := Oom.dot (Int.ofNat 1) (Oom.L 16) q1023
   let q1406 := Oom.dot (Int.ofNat 4) Oom.dotU q1405
   let q1407 := Oom.dot (Int.ofNat 1) (Oom.L 16) q1022
   let q1408 := Oom.dot (Int.ofNat 3) Oom.dotU q1407
   let q1409 := Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q1024)
   let q1410 := Oom.dot (Int.ofNat 13) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q1027)
   have q1424 := Oom.fuse_left _ _ _ _ _ _ q561 q154 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1425 := Oom.fuse_left _ _ _ _ _ _ q1424 q541 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1426 := Oom.fuse_left _ _ _ _ _ _ q1425 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1427 := Oom.fuse_left _ _ _ _ _ _ q1426 q717 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1428 := Oom.fuse_left _ _ _ _ _ _ q1427 q930 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1429 := Oom.fuse_left _ _ _ _ _ _ q1428 q1019 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1430 := Oom.fuse_cancel _ _ _ _ _ _ q1429 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1431 := Oom.fuse_both _ _ _ _ _ _ q1430 Oom.dotU (Int.ofNat 4) (Int.ofNat 4) (Int.ofNat 8) rfl
   have q1433 := Oom.fuse_left _ _ _ _ _ _ q1425 q717 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1434 := Oom.fuse_left _ _ _ _ _ _ q1433 q930 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1435 := Oom.fuse_left _ _ _ _ _ _ q1434 q1019 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1436 := Oom.fuse_cancel _ _ _ _ _ _ q1435 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1437 := Oom.fuse_both _ _ _ _ _ _ q1436 Oom.dotU (Int.ofNat 3) (Int.ofNat 4) (Int.ofNat 7) rfl
   have q1439 := Oom.fuse_left _ _ _ _ _ _ q1425 q669 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1440 := Oom.fuse_left _ _ _ _ _ _ q1439 q717 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1441 := Oom.fuse_left _ _ _ _ _ _ q1440 q930 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1442 := Oom.fuse_left _ _ _ _ _ _ q1441 q1019 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1443 := Oom.fuse_cancel _ _ _ _ _ _ q1442 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1444 := Oom.fuse_both _ _ _ _ _ _ q1443 Oom.dotU (Int.ofNat 15) (Int.ofNat 4) (Int.ofNat 19) rfl
   have q1446 := Oom.fuse_left _ _ _ _ _ _ q560 q99 (Int.negSucc 99998) (Int.negSucc 99998) rfl
   have q1447 := Oom.fuse_left _ _ _ _ _ _ q1446 q154 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1448 := Oom.fuse_left _ _ _ _ _ _ q1447 q541 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1449 := Oom.fuse_left _ _ _ _ _ _ q1448 q644 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1450 := Oom.fuse_left _ _ _ _ _ _ q1449 q717 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1451 := Oom.fuse_left _ _ _ _ _ _ q1450 q930 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1452 := Oom.fuse_left _ _ _ _ _ _ q1451 q1019 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1453 := Oom.fuse_cancel _ _ _ _ _ _ q1452 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1454 := Oom.fuse_both _ _ _ _ _ _ q1453 Oom.dotU (Int.ofNat 20) (Int.ofNat 4) (Int.ofNat 24) rfl
   have q1456 := Oom.fuse_left _ _ _ _ _ _ q1448 q717 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1457 := Oom.fuse_left _ _ _ _ _ _ q1456 q930 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1458 := Oom.fuse_left _ _ _ _ _ _ q1457 q1019 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1459 := Oom.fuse_cancel _ _ _ _ _ _ q1458 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1460 := Oom.fuse_both _ _ _ _ _ _ q1459 Oom.dotU (Int.ofNat 13) (Int.ofNat 4) (Int.ofNat 17) rfl
   have q1464 := fun (q1402 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ)) → False)
     (q1403 : Oom.Miss true q546 → Oom.Miss true q720 → Oom.Miss true q722 → Oom.Miss true q934 → Oom.Miss true q1404 → Oom.Miss true q1406 → Oom.Miss true q1408 → Oom.Miss true q1409 → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L 16) q1026)) → Oom.Miss true q1410 → False) (q1411 : Oom.Miss true q546) (q1412 : Oom.Miss true q720) (q1413 : Oom.Miss true q722) (q1414 : Oom.Miss true q934) (q1415 : Oom.Miss true (Oom.dot
     (Int.ofNat 7) Oom.dotU q1022)) (q1416 : Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU q1023)) (q1417 : Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU q1024)) (q1418 : Oom.Miss true (Oom.dot (Int.ofNat 24) Oom.dotU q1026))
     (q1419 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU q1027)) => have q1421 := (fun (q1420 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) => q1402 q1420 :);
     have q1423 := (Oom.weaken true true (Int.ofNat 1) (Int.ofNat 7) q1022 rfl q1415 :); have q1463 := (fun (q1422 : Oom.Holds false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ))) =>
     have q1432 := (Oom.fuse_pos _ _ _ _ _ _ q1431 rfl rfl rfl true _ q1416 q1422 :); have q1438 := (Oom.fuse_pos _ _ _ _ _ _ q1437 rfl rfl rfl true _ q1415 q1422 :);
     have q1445 := (Oom.fuse_pos _ _ _ _ _ _ q1444 rfl rfl rfl true _ q1417 q1422 :); have q1455 := (Oom.fuse_pos _ _ _ _ _ _ q1454 rfl rfl rfl true _ q1418 q1422 :);
     have q1461 := (Oom.fuse_pos _ _ _ _ _ _ q1460 rfl rfl rfl true _ q1419 q1422 :); (q1403 q1411 q1412 q1413 q1414 q1423 q1432 q1438 q1445 q1455 q1461 :) :); (Oom.pivot _ _ q1421 q1463 :)
   have q1465 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 16) 4 (@Eq.refl Bool true)
   let q1467 := Oom.L (Nat.clog 2 c.h)
   let q1468 := Oom.dot (Int.ofNat 1) q99 Oom.dotZ
   let q1469 := Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1467 (Oom.dot (Int.ofNat 1) q644 q1468))
   have q1484 := Oom.fuse_both _ _ _ _ _ _ q560 q99 (Int.negSucc 99999) (Int.ofNat 1) (Int.negSucc 99998) rfl
   have q1485 := Oom.fuse_left _ _ _ _ _ _ q1484 q154 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1486 := Oom.fuse_left _ _ _ _ _ _ q1485 q541 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1487 := Oom.fuse_right _ _ _ _ _ _ q1486 q644 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1488 := Oom.fuse_left _ _ _ _ _ _ q1487 q717 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1489 := Oom.fuse_left _ _ _ _ _ _ q1488 q930 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1490 := Oom.fuse_left _ _ _ _ _ _ q1489 q1019 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1491 := Oom.fuse_left _ _ _ _ _ _ q1490 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1492 := Oom.fuse_cancel _ _ _ _ _ _ q1491 q1467 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1493 := Oom.fuse_both _ _ _ _ _ _ q1492 Oom.dotU (Int.ofNat 6) (Int.ofNat 14) (Int.ofNat 20) rfl
   have q1497 := fun (q1466 : Oom.Miss false q1469 → False)
     (q1470 : Oom.Miss true q546 → Oom.Miss true q720 → Oom.Miss true q722 → Oom.Miss true q934 → Oom.Miss true q1404 → Oom.Miss true q1406 → Oom.Miss true q1408 → Oom.Miss true q1409 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot
     (Int.ofNat 1) q1467 q1407)) → Oom.Miss true q1410 → False) (q1471 : Oom.Miss true q546) (q1472 : Oom.Miss true q720) (q1473 : Oom.Miss true q722) (q1474 : Oom.Miss true q934) (q1475 : Oom.Miss true q1404) (q1476 : Oom.Miss true q1406)
     (q1477 : Oom.Miss true q1408) (q1478 : Oom.Miss true q1409) (q1479 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q1026))) (q1480 : Oom.Miss true q1410) => have q1482 := (fun
     (q1481 : Oom.Miss false q1469) => q1466 q1481 :); have q1496 := (fun (q1483 : Oom.Holds false q1469) => have q1494 := (Oom.fuse_pos _ _ _ _ _ _ q1493 rfl rfl rfl true _ q1479 q1483 :);
     (q1470 q1471 q1472 q1473 q1474 q1475 q1476 q1477 q1478 q1494 q1480 :) :); (Oom.pivot _ _ q1482 q1496 :)
   have q1498 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.h_eq c)))
   have q1499 := Oom.fuse_right _ _ _ _ _ _ q56 q99 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1500 := Oom.fuse_right _ _ _ _ _ _ q1499 q644 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q1501 := Oom.L (Nat.clog 2 (c.p ^ shield 10000))
   have q1502 := Oom.fuse_left _ _ _ _ _ _ q1500 q1501 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1503 := Oom.fuse_cancel _ _ _ _ _ _ q1502 q1467 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1504 := Oom.fuse_both _ _ _ _ _ _ q1503 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) rfl
   have q1505 := Oom.fuse_cancel _ _ _ _ _ _ q62 q99 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1506 := Oom.fuse_cancel _ _ _ _ _ _ q1505 q644 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1507 := Oom.fuse_cancel _ _ _ _ _ _ q1506 q1501 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1508 := Oom.fuse_both _ _ _ _ _ _ q1507 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q1510 := Oom.L (Nat.clog 2 c.p * shield 10000)
   let q1511 := Oom.L (Nat.clog 2 c.p)
   have q1514 := fun (q1509 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1510 (Oom.dot (Int.ofNat 1) (Oom.L (shield 10000)) (Oom.dot (Int.ofNat 1) q1511 Oom.dotZ))))) (q1512 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1510 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1510 _ _ _ (@Oom.Order.step _ _ q1511 _ _ _ rfl) rfl) q1509) q1512
   have q1515 := Oom.fuse_left _ _ _ _ _ _ q1500 q1511 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1516 := Oom.fuse_left _ _ _ _ _ _ q1515 (Oom.L (shield 10000)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1517 := Oom.fuse_cancel _ _ _ _ _ _ q1516 q1510 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1518 := Oom.fuse_both _ _ _ _ _ _ q1517 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
   have q1519 := Oom.fuse_left _ _ _ _ _ _ q62 q99 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1520 := Oom.fuse_left _ _ _ _ _ _ q1519 q644 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1521 := Oom.fuse_left _ _ _ _ _ _ q1520 q1511 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1522 := Oom.fuse_cancel _ _ _ _ _ _ q1521 (Oom.L (shield 10000)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1523 := Oom.fuse_both _ _ _ _ _ _ q1522 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) rfl
   have q1524 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.p_eq c)))
   have q1525 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dp))
   have q1526 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.dp_eq c))
   let q1528 := Oom.L (c.M * c.S)
   let q1529 := Oom.L c.S
   have q1531 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.M * c.S))
   have q1533 := fun (q1527 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1528 (Oom.dot (Int.ofNat 1) q1529 (Oom.dot (Int.ofNat 1) q644 Oom.dotZ))))) (q1530 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1528 Oom.dotZ))) => And.left q1531 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1528 _ _ _ (@Oom.Order.step _ _ q644 q1529 _ _ rfl) rfl) q1527) q1530
   have q1534 := Oom.fuse_cancel _ _ _ _ _ _ q1499 q644 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1535 := Oom.fuse_left _ _ _ _ _ _ q1534 q1529 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1536 := Oom.fuse_cancel _ _ _ _ _ _ q1535 q1528 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1537 := Oom.fuse_both _ _ _ _ _ _ q1536 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1538 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.S_eq c))
   let q1539 := Oom.L (2 ^ c.dS)
   have q1540 := Oom.fuse_left _ _ _ _ _ _ q1499 q1539 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1541 := Oom.fuse_cancel _ _ _ _ _ _ q1540 q1529 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1542 := Oom.fuse_both _ _ _ _ _ _ q1541 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1543 := Oom.fuse_cancel _ _ _ _ _ _ q1505 q1539 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1544 := Oom.fuse_both _ _ _ _ _ _ q1543 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1545 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1539 q1468)) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dS)))
   have q1546 := Oom.fuse_pos _ _ _ _ _ _ q1544 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1545
   have q1547 := Oom.fuse_neg _ _ _ _ _ _ q1542 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1546
   have q1548 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1529 (Oom.dot (Int.ofNat 1) q1539 Oom.dotZ)))) _ q1538 q1547
   have q1549 := Oom.fuse_cancel _ _ _ _ _ _ q1505 q1529 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1550 := Oom.fuse_both _ _ _ _ _ _ q1549 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1551 := Oom.fuse_pos _ _ _ _ _ _ q1550 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1548)
   have q1552 := Oom.fuse_neg _ _ _ _ _ _ q1537 rfl rfl rfl false false q1551
   have q1553 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20)
   have q1554 := Oom.fuse_right _ _ _ _ _ _ q1553 q68 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 49999999999999999999999999999999999) rfl
   have q1555 := Oom.fuse_cancel _ _ _ _ _ _ q1554 q99 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1556 := Oom.fuse_both _ _ _ _ _ _ q1555 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 59))
   have q1557 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000) (Int.ofNat 1)
   have q1558 := Oom.fuse_right _ _ _ _ _ _ q1557 q37 (Int.negSucc 999999999999999999) (Int.negSucc 49999999999999999999999999999999999999999999999999999) rfl
   have q1559 := Oom.fuse_cancel _ _ _ _ _ _ q1558 q68 (Int.negSucc 49999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1560 := Oom.fuse_both _ _ _ _ _ _ q1559 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q1561 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000000000000000000000) (Int.ofNat 50000000000000000000000000000000000000000000000000000000000000000000003)
   have q1562 := Oom.fuse_cancel _ _ _ _ _ _ q1561 q37 (Int.negSucc 49999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1563 := @Eq.refl ℤ (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000002)
   have q1564 := Oom.fuse_both _ _ _ _ _ _ q1562 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1563
   have q1565 := Oom.fuse_pos _ _ _ _ _ _ q1564 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q869
   have q1566 := Oom.fuse_pos _ _ _ _ _ _ q1560 rfl rfl rfl true _ q1565 q820
   have q1567 := Oom.fuse_pos _ _ _ _ _ _ q1556 rfl rfl rfl true _ q1566 q1280
   have q1570 := fun (q1568 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q644 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.M_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q644 _ _ rfl) q1568)
   have q1571 := Oom.fuse_left _ _ _ _ _ _ q56 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1572 := Oom.fuse_cancel _ _ _ _ _ _ q1571 q644 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1573 := Oom.fuse_both _ _ _ _ _ _ q1572 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
   have q1574 := Oom.fuse_cancel _ _ _ _ _ _ q62 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1575 := Oom.fuse_both _ _ _ _ _ _ q1574 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
   have q1576 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
   have q1577 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) q1576
   have q1578 := Oom.fuse_pos _ _ _ _ _ _ q1575 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1577
   have q1579 := Oom.fuse_neg _ _ _ _ _ _ q1573 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1578
   have q1580 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1570 q1579)
   have q1581 := Oom.fuse_cancel _ _ _ _ _ _ q1519 q644 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1582 := Oom.fuse_both _ _ _ _ _ _ q1581 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) rfl
   have q1583 := Oom.fuse_pos _ _ _ _ _ _ q1582 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1567 q1580
   have q1584 := Oom.fuse_cancel _ _ _ _ _ _ q1500 q1528 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1585 := Oom.fuse_both _ _ _ _ _ _ q1584 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1586 := Oom.fuse_neg _ _ _ _ _ _ q1585 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1583
   have q1587 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1533 q1552 q1586)
   have q1588 := Oom.fuse_cancel _ _ _ _ _ _ q1506 q1528 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1589 := Oom.fuse_both _ _ _ _ _ _ q1588 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1590 := Oom.fuse_pos _ _ _ _ _ _ q1589 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1587
   have q1591 := Oom.fuse_left _ _ _ _ _ _ q1500 q1528 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1592 := Oom.fuse_cancel _ _ _ _ _ _ q1591 (Oom.L c.dp) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1593 := Oom.fuse_both _ _ _ _ _ _ q1592 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1594 := Oom.fuse_neg _ _ _ _ _ _ q1593 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1590
   have q1595 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dp) (Oom.dot (Int.ofNat 1) q1528 Oom.dotZ)))) _ q1526 q1594
   have q1596 := Oom.fuse_cancel _ _ _ _ _ _ q1506 (Oom.L c.dp) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1597 := Oom.fuse_both _ _ _ _ _ _ q1596 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1598 := Oom.fuse_pos _ _ _ _ _ _ q1597 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1595)
   have q1599 := Oom.fuse_left _ _ _ _ _ _ q1500 (Oom.L c.dp) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1600 := Oom.L (Nat.clog 2 (2 ^ c.dp))
   have q1601 := Oom.fuse_cancel _ _ _ _ _ _ q1599 q1600 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1602 := Oom.fuse_both _ _ _ _ _ _ q1601 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1603 := Oom.fuse_neg _ _ _ _ _ _ q1602 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1598
   have q1604 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1600 (Oom.dot (Int.ofNat 1) (Oom.L c.dp) Oom.dotZ)))) _ q1525 q1603
   have q1605 := Oom.fuse_cancel _ _ _ _ _ _ q1506 q1600 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1606 := Oom.fuse_both _ _ _ _ _ _ q1605 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1607 := Oom.fuse_pos _ _ _ _ _ _ q1606 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1604)
   have q1608 := Oom.fuse_left _ _ _ _ _ _ q1500 q1600 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1609 := Oom.fuse_cancel _ _ _ _ _ _ q1608 q1511 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1610 := Oom.fuse_both _ _ _ _ _ _ q1609 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1611 := Oom.fuse_neg _ _ _ _ _ _ q1610 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1607
   have q1612 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1511 (Oom.dot (Int.ofNat 1) q1600 Oom.dotZ)))) _ q1524 q1611
   have q1613 := Oom.fuse_cancel _ _ _ _ _ _ q1506 q1511 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1614 := Oom.fuse_both _ _ _ _ _ _ q1613 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1615 := Oom.fuse_pos _ _ _ _ _ _ q1614 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1612)
   have q1616 := Oom.fuse_pos _ _ _ _ _ _ q1523 rfl rfl rfl true _ q1615 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 10000 (@shield_eq _) 14 (@Eq.refl Bool true)))
   have q1617 := Oom.fuse_neg _ _ _ _ _ _ q1518 rfl rfl rfl false false q1616
   have q1618 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000) (Int.ofNat 1)
   have q1619 := Oom.fuse_right _ _ _ _ _ _ q1618 q37 (Int.negSucc 999999999999999999) (Int.negSucc 499999999999999999999999999999999999999999999999999999) rfl
   have q1620 := Oom.fuse_cancel _ _ _ _ _ _ q1619 q68 (Int.negSucc 499999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1621 := Oom.fuse_both _ _ _ _ _ _ q1620 Oom.dotU (Int.negSucc 36) (Int.ofNat 0) (Int.negSucc 36) (@Eq.refl ℤ (Int.negSucc 36))
   have q1622 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000000000000000000) (Int.ofNat 500000000000000000000000000000000000000000000000000000000000000000000037)
   have q1623 := Oom.fuse_cancel _ _ _ _ _ _ q1622 q37 (Int.negSucc 499999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1624 := @Eq.refl ℤ (Int.negSucc 500000000000000000000000000000000000000000000000000000000000000000000036)
   have q1625 := Oom.fuse_both _ _ _ _ _ _ q1623 Oom.dotU (Int.negSucc 36) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1624
   have q1626 := Oom.fuse_pos _ _ _ _ _ _ q1625 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q869
   have q1627 := Oom.fuse_pos _ _ _ _ _ _ q1621 rfl rfl rfl true _ q1626 q820
   have q1628 := Oom.fuse_right _ _ _ _ _ _ q706 q68 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 499999999999999999999999999999999999) rfl
   have q1629 := Oom.fuse_cancel _ _ _ _ _ _ q1628 q99 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1630 := Oom.fuse_both _ _ _ _ _ _ q1629 Oom.dotU (Int.negSucc 73) (Int.ofNat 0) (Int.negSucc 36) (@Eq.refl ℤ (Int.negSucc 73))
   have q1631 := Oom.fuse_pos _ _ _ _ _ _ q1630 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1627 q1280
   have q1632 := Oom.fuse_both _ _ _ _ _ _ q1581 Oom.dotU (Int.negSucc 14) (Int.negSucc 58) (Int.negSucc 73) rfl
   have q1633 := Oom.fuse_pos _ _ _ _ _ _ q1632 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1631 q1580
   have q1634 := Oom.fuse_cancel _ _ _ _ _ _ q1500 q1510 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1635 := Oom.fuse_both _ _ _ _ _ _ q1634 Oom.dotU (Int.negSucc 0) (Int.ofNat 14) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
   have q1636 := Oom.fuse_neg _ _ _ _ _ _ q1635 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1633
   have q1637 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1514 q1617 q1636)
   have q1638 := Oom.fuse_cancel _ _ _ _ _ _ q1506 q1510 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1639 := Oom.fuse_both _ _ _ _ _ _ q1638 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1640 := Oom.fuse_pos _ _ _ _ _ _ q1639 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1637
   have q1641 := Oom.fuse_left _ _ _ _ _ _ q1500 q1510 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1642 := Oom.fuse_cancel _ _ _ _ _ _ q1641 q1501 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1643 := Oom.fuse_both _ _ _ _ _ _ q1642 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
   have q1644 := Oom.fuse_neg _ _ _ _ _ _ q1643 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1640
   have q1645 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1501 (Oom.dot (Int.ofNat 1) q1510 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.pow _ _)) q1644
   have q1646 := Oom.fuse_pos _ _ _ _ _ _ q1508 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1645)
   have q1647 := Oom.fuse_neg _ _ _ _ _ _ q1504 rfl rfl rfl false false q1646
   have q1648 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1467 (Oom.dot (Int.ofNat 1) q1501 Oom.dotZ)))) _ q1498 q1647
   let q1650 := Oom.L (Nat.clog 2 f.d)
   let q1651 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1650 (Oom.dot (Int.ofNat 1) q1467 Oom.dotZ))
   let q1653 := Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q1650 q1407)
   have q1667 := Oom.fuse_left _ _ _ _ _ _ q1435 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1668 := Oom.fuse_right _ _ _ _ _ _ q1667 q1467 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1669 := Oom.fuse_cancel _ _ _ _ _ _ q1668 q1650 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1670 := Oom.fuse_both _ _ _ _ _ _ q1669 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
   have q1674 := fun (q1649 : Oom.Miss false q1651 → False)
     (q1652 : Oom.Miss true q546 → Oom.Miss true q720 → Oom.Miss true q722 → Oom.Miss true q934 → Oom.Miss true q1404 → Oom.Miss true q1406 → Oom.Miss true q1408 → Oom.Miss true q1409 → Oom.Miss true q1653 → Oom.Miss true q1410 → False)
     (q1654 : Oom.Miss true q546) (q1655 : Oom.Miss true q720) (q1656 : Oom.Miss true q722) (q1657 : Oom.Miss true q934) (q1658 : Oom.Miss true q1404) (q1659 : Oom.Miss true q1406) (q1660 : Oom.Miss true q1408) (q1661 : Oom.Miss true q1409)
     (q1662 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q1467 q1407))) (q1663 : Oom.Miss true q1410) => have q1665 := (fun (q1664 : Oom.Miss false q1651) => q1649 q1664 :); have q1673 := (fun
     (q1666 : Oom.Holds false q1651) => have q1671 := (Oom.fuse_pos _ _ _ _ _ _ q1670 rfl rfl rfl true _ q1662 q1666 :); (q1652 q1654 q1655 q1656 q1657 q1658 q1659 q1660 q1661 q1671 q1663 :) :); (Oom.pivot _ _ q1665 q1673 :)
   have q1675 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (@Focus.d_top c f))
   let q1677 := Nat.clog 2 q1219
   let q1678 := Oom.L q1677
   let q1679 := Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q1678 q1468)
   have q1694 := Oom.fuse_left _ _ _ _ _ _ q1486 q717 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1695 := Oom.fuse_left _ _ _ _ _ _ q1694 q930 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1696 := Oom.fuse_left _ _ _ _ _ _ q1695 q1019 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1697 := Oom.fuse_left _ _ _ _ _ _ q1696 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1698 := Oom.fuse_cancel _ _ _ _ _ _ q1697 q1678 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1699 := Oom.fuse_both _ _ _ _ _ _ q1698 Oom.dotU (Int.ofNat 6) (Int.ofNat 7) (Int.ofNat 13) rfl
   have q1703 := fun (q1676 : Oom.Miss false q1679 → False)
     (q1680 : Oom.Miss true q546 → Oom.Miss true q720 → Oom.Miss true q722 → Oom.Miss true q934 → Oom.Miss true q1404 → Oom.Miss true q1406 → Oom.Miss true q1408 → Oom.Miss true q1409 → Oom.Miss true q1653 → Oom.Miss true (Oom.dot
     (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q1678 q1407)) → False) (q1681 : Oom.Miss true q546) (q1682 : Oom.Miss true q720) (q1683 : Oom.Miss true q722) (q1684 : Oom.Miss true q934) (q1685 : Oom.Miss true q1404)
     (q1686 : Oom.Miss true q1406) (q1687 : Oom.Miss true q1408) (q1688 : Oom.Miss true q1409) (q1689 : Oom.Miss true q1653) (q1690 : Oom.Miss true q1410) => have q1692 := (fun (q1691 : Oom.Miss false q1679) => q1676 q1691 :);
     have q1702 := (fun (q1693 : Oom.Holds false q1679) => have q1700 := (Oom.fuse_pos _ _ _ _ _ _ q1699 rfl rfl rfl true _ q1690 q1693 :); (q1680 q1681 q1682 q1683 q1684 q1685 q1686 q1687 q1688 q1689 q1700 :) :);
     (Oom.pivot _ _ q1692 q1702 :)
   let q1705 := Oom.L (Nat.clog 2 c.s * shield 104)
   let q1706 := Oom.L (Nat.clog 2 c.s)
   have q1709 := fun (q1704 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1705 (Oom.dot (Int.ofNat 1) (Oom.L (shield 104)) (Oom.dot (Int.ofNat 1) q1706 Oom.dotZ))))) (q1707 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1705 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1705 _ _ _ (@Oom.Order.step _ _ q1706 _ _ _ rfl) rfl) q1704) q1707
   have q1710 := Oom.fuse_left _ _ _ _ _ _ q1499 q1706 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1711 := Oom.fuse_left _ _ _ _ _ _ q1710 (Oom.L (shield 104)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1712 := Oom.fuse_cancel _ _ _ _ _ _ q1711 q1705 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1713 := Oom.fuse_both _ _ _ _ _ _ q1712 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
   have q1714 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.s_eq c)))
   have q1715 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.S))
   have q1716 := Oom.fuse_left _ _ _ _ _ _ q1499 q1529 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1717 := Oom.L (Nat.clog 2 (2 ^ c.S))
   have q1718 := Oom.fuse_cancel _ _ _ _ _ _ q1716 q1717 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1719 := Oom.fuse_both _ _ _ _ _ _ q1718 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1720 := Oom.fuse_neg _ _ _ _ _ _ q1719 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1551
   have q1721 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1717 (Oom.dot (Int.ofNat 1) q1529 Oom.dotZ)))) _ q1715 q1720
   have q1722 := Oom.fuse_cancel _ _ _ _ _ _ q1505 q1717 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1723 := Oom.fuse_both _ _ _ _ _ _ q1722 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1724 := Oom.fuse_pos _ _ _ _ _ _ q1723 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1721)
   have q1725 := Oom.fuse_left _ _ _ _ _ _ q1499 q1717 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1726 := Oom.fuse_cancel _ _ _ _ _ _ q1725 q1706 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1727 := Oom.fuse_both _ _ _ _ _ _ q1726 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1728 := Oom.fuse_neg _ _ _ _ _ _ q1727 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1724
   have q1729 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1706 (Oom.dot (Int.ofNat 1) q1717 Oom.dotZ)))) _ q1714 q1728
   have q1730 := Oom.fuse_cancel _ _ _ _ _ _ q1505 q1706 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1731 := Oom.fuse_both _ _ _ _ _ _ q1730 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1732 := Oom.fuse_pos _ _ _ _ _ _ q1731 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1729)
   have q1733 := Oom.fuse_left _ _ _ _ _ _ q1519 q1706 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1734 := Oom.fuse_cancel _ _ _ _ _ _ q1733 (Oom.L (shield 104)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1735 := Oom.fuse_both _ _ _ _ _ _ q1734 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1736 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 104)) Oom.dotZ)) (Oom.Laws.L_num_up _ _ (shield_eq 104) 7 rfl)
   have q1737 := Oom.fuse_pos _ _ _ _ _ _ q1735 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1732 q1736
   have q1738 := Oom.fuse_neg _ _ _ _ _ _ q1713 rfl rfl rfl false false q1737
   have q1739 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 8)
   have q1740 := Oom.fuse_right _ _ _ _ _ _ q1739 q68 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 124999999999999999999999999999999999) rfl
   have q1741 := Oom.fuse_cancel _ _ _ _ _ _ q1740 q99 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1742 := Oom.fuse_both _ _ _ _ _ _ q1741 Oom.dotU (Int.negSucc 7) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 7))
   have q1743 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 125000000000000000000000000000000000) (Int.ofNat 1)
   have q1744 := Oom.fuse_right _ _ _ _ _ _ q1743 q37 (Int.negSucc 999999999999999999) (Int.negSucc 124999999999999999999999999999999999999999999999999999) rfl
   have q1745 := Oom.fuse_cancel _ _ _ _ _ _ q1744 q68 (Int.negSucc 124999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1746 := Oom.fuse_both _ _ _ _ _ _ q1745 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1747 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 125000000000000000000000000000000000000000000000000000) (Int.ofNat 125000000000000000000000000000000000000000000000000000000000000000000001)
   have q1748 := Oom.fuse_cancel _ _ _ _ _ _ q1747 q37 (Int.negSucc 124999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1749 := @Eq.refl ℤ (Int.negSucc 125000000000000000000000000000000000000000000000000000000000000000000000)
   have q1750 := Oom.fuse_both _ _ _ _ _ _ q1748 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1749
   have q1751 := Oom.fuse_pos _ _ _ _ _ _ q1750 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q869
   have q1752 := Oom.fuse_pos _ _ _ _ _ _ q1746 rfl rfl rfl true _ q1751 q820
   have q1753 := Oom.fuse_pos _ _ _ _ _ _ q1742 rfl rfl rfl true _ q1752 q1280
   have q1754 := Oom.fuse_cancel _ _ _ _ _ _ q1499 q1705 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1755 := Oom.fuse_both _ _ _ _ _ _ q1754 Oom.dotU (Int.negSucc 0) (Int.ofNat 7) (Int.negSucc 7) rfl
   have q1756 := Oom.fuse_neg _ _ _ _ _ _ q1755 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1753
   have q1757 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1709 q1738 q1756)
   have q1758 := Oom.fuse_cancel _ _ _ _ _ _ q1505 q1705 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1759 := Oom.fuse_both _ _ _ _ _ _ q1758 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
   have q1760 := Oom.fuse_pos _ _ _ _ _ _ q1759 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1757
   have q1761 := Oom.fuse_left _ _ _ _ _ _ q1499 q1705 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1762 := Oom.fuse_cancel _ _ _ _ _ _ q1761 q1678 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1763 := Oom.fuse_both _ _ _ _ _ _ q1762 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
   have q1764 := Oom.fuse_neg _ _ _ _ _ _ q1763 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1760
   have q1765 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1678 (Oom.dot (Int.ofNat 1) q1705 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1677 _ (@Oom.C.pow _ _)) q1764
   let q1767 := Nat.clog 2 f.d + q1677
   let q1768 := Oom.L q1767
   let q1769 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1768 q1407)
   have q1785 := Oom.fuse_right _ _ _ _ _ _ q62 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1786 := Oom.fuse_right _ _ _ _ _ _ q1785 q99 (Int.negSucc 99999) (Int.negSucc 99999) rfl
   have q1787 := Oom.fuse_right _ _ _ _ _ _ q1786 q154 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1788 := Oom.fuse_right _ _ _ _ _ _ q1787 q541 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1789 := Oom.fuse_right _ _ _ _ _ _ q1788 q717 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1790 := Oom.fuse_right _ _ _ _ _ _ q1789 q930 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1791 := Oom.fuse_right _ _ _ _ _ _ q1790 q1019 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1792 := Oom.fuse_right _ _ _ _ _ _ q1791 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1793 := Oom.fuse_left _ _ _ _ _ _ q1792 q1650 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1794 := Oom.fuse_cancel _ _ _ _ _ _ q1793 q1768 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1795 := Oom.fuse_both _ _ _ _ _ _ q1794 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 6) rfl
   have q1797 := Oom.fuse_left _ _ _ _ _ _ q1792 q1678 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1798 := Oom.fuse_cancel _ _ _ _ _ _ q1797 q1768 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1799 := Oom.fuse_both _ _ _ _ _ _ q1798 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
   have q1802 := fun (q1766 : Oom.Miss true q546 → Oom.Miss true q720 → Oom.Miss true q722 → Oom.Miss true q934 → Oom.Miss true q1404 → Oom.Miss true q1406 → Oom.Miss true q1408 → Oom.Miss true q1769 → Oom.Miss true q1409 → False)
     (q1770 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1768 (Oom.dot (Int.ofNat 1) q1650 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1768 (Oom.dot
     (Int.ofNat 1) q1678 Oom.dotZ))) → False) (q1771 : Oom.Miss true q546) (q1772 : Oom.Miss true q720) (q1773 : Oom.Miss true q722) (q1774 : Oom.Miss true q934) (q1775 : Oom.Miss true q1404) (q1776 : Oom.Miss true q1406)
     (q1777 : Oom.Miss true q1408) (q1778 : Oom.Miss true q1409) (q1779 : Oom.Miss true q1653) (q1780 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q1678 q1407))) => have q1783 := (fun
     (q1781 : Oom.Miss true q1769) => q1766 q1771 q1772 q1773 q1774 q1775 q1776 q1777 q1781 q1778 :); have q1801 := (fun (q1784 : Oom.Holds true q1769) => have q1796 := (Oom.fuse_pos _ _ _ _ _ _ q1795 rfl rfl rfl false _ q1779 q1784 :);
     have q1800 := (Oom.fuse_pos _ _ _ _ _ _ q1799 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1780 q1784 :); (q1770 q1796 q1800 :) :); (Oom.pivot _ _ q1783 q1801 :)
   let q1804 := Oom.L (Nat.clog 2 f.w)
   let q1805 := Oom.dot (Int.ofNat 1) q1768 Oom.dotZ
   let q1806 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1804 q1805)
   let q1808 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1804 q1407)
   have q1821 := Oom.fuse_right _ _ _ _ _ _ q1667 q1768 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1822 := Oom.fuse_cancel _ _ _ _ _ _ q1821 q1804 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1823 := Oom.fuse_both _ _ _ _ _ _ q1822 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q1827 := fun (q1803 : Oom.Miss false q1806 → False)
     (q1807 : Oom.Miss true q546 → Oom.Miss true q720 → Oom.Miss true q722 → Oom.Miss true q934 → Oom.Miss true q1404 → Oom.Miss true q1406 → Oom.Miss true q1408 → Oom.Miss true q1808 → Oom.Miss true q1409 → False)
     (q1809 : Oom.Miss true q546) (q1810 : Oom.Miss true q720) (q1811 : Oom.Miss true q722) (q1812 : Oom.Miss true q934) (q1813 : Oom.Miss true q1404) (q1814 : Oom.Miss true q1406) (q1815 : Oom.Miss true q1408) (q1816 : Oom.Miss true q1769)
     (q1817 : Oom.Miss true q1409) => have q1819 := (fun (q1818 : Oom.Miss false q1806) => q1803 q1818 :); have q1826 := (fun (q1820 : Oom.Holds false q1806) => have q1824 := (Oom.fuse_pos _ _ _ _ _ _ q1823 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1816 q1820 :); (q1807 q1809 q1810 q1811 q1812 q1813 q1814 q1815 q1824 q1817 :) :); (Oom.pivot _ _ q1819 q1826 :)
   have q1828 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (@Focus.w_eq c f))
   have q1829 := Oom.fuse_right _ _ _ _ _ _ q56 q1768 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q1830 := Oom.L (Nat.clog 2 q1220)
   have q1831 := Oom.fuse_left _ _ _ _ _ _ q1829 q1830 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1832 := Oom.fuse_cancel _ _ _ _ _ _ q1831 q1804 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1833 := Oom.fuse_both _ _ _ _ _ _ q1832 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1834 := Oom.fuse_cancel _ _ _ _ _ _ q62 q1768 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1835 := Oom.fuse_cancel _ _ _ _ _ _ q1834 q1830 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1836 := Oom.fuse_both _ _ _ _ _ _ q1835 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1837 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1830 q1805)) (@Oom.Laws.L_leRow _ q1767 (@Oom.C.mul _ q1219))
   have q1838 := Oom.fuse_pos _ _ _ _ _ _ q1836 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1837
   have q1839 := Oom.fuse_neg _ _ _ _ _ _ q1833 rfl rfl rfl false false q1838
   have q1840 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1804 (Oom.dot (Int.ofNat 1) q1830 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1828) q1839
   let q1842 := Nat.clog 2 q1196
   let q1843 := Oom.L q1842
   let q1844 := Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) q1843 (Oom.dot (Int.ofNat 1) q669 Oom.dotZ))
   have q1858 := Oom.fuse_right _ _ _ _ _ _ q1425 q669 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1859 := Oom.fuse_left _ _ _ _ _ _ q1858 q717 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1860 := Oom.fuse_left _ _ _ _ _ _ q1859 q930 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1861 := Oom.fuse_left _ _ _ _ _ _ q1860 q1019 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1862 := Oom.fuse_left _ _ _ _ _ _ q1861 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1863 := Oom.fuse_cancel _ _ _ _ _ _ q1862 q1843 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1864 := Oom.fuse_both _ _ _ _ _ _ q1863 Oom.dotU (Int.ofNat 5) (Int.ofNat 10) (Int.ofNat 15) rfl
   have q1868 := fun (q1841 : Oom.Miss false q1844 → False)
     (q1845 : Oom.Miss true q546 → Oom.Miss true q720 → Oom.Miss true q722 → Oom.Miss true q934 → Oom.Miss true q1404 → Oom.Miss true q1406 → Oom.Miss true q1408 → Oom.Miss true q1808 → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
     (Int.ofNat 1) q1843 q1407)) → False) (q1846 : Oom.Miss true q546) (q1847 : Oom.Miss true q720) (q1848 : Oom.Miss true q722) (q1849 : Oom.Miss true q934) (q1850 : Oom.Miss true q1404) (q1851 : Oom.Miss true q1406)
     (q1852 : Oom.Miss true q1408) (q1853 : Oom.Miss true q1808) (q1854 : Oom.Miss true q1409) => have q1856 := (fun (q1855 : Oom.Miss false q1844) => q1841 q1855 :); have q1867 := (fun (q1857 : Oom.Holds false q1844) =>
     have q1865 := (Oom.fuse_pos _ _ _ _ _ _ q1864 rfl rfl rfl true _ q1854 q1857 :); (q1845 q1846 q1847 q1848 q1849 q1850 q1851 q1852 q1853 q1865 :) :); (Oom.pivot _ _ q1856 q1867 :)
   have q1869 := Oom.fuse_right _ _ _ _ _ _ q56 q669 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q1870 := Oom.L (Nat.clog 2 c.r0 * shield 1000)
   have q1871 := Oom.fuse_left _ _ _ _ _ _ q1869 q1870 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1872 := Oom.fuse_cancel _ _ _ _ _ _ q1871 q1843 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1873 := Oom.fuse_both _ _ _ _ _ _ q1872 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
   let q1875 := Oom.L (Nat.clog 2 c.r0)
   have q1878 := fun (q1874 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1870 (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000)) (Oom.dot (Int.ofNat 1) q1875 Oom.dotZ))))) (q1876 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1870 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1870 _ _ _ (@Oom.Order.step _ _ q1875 _ _ _ rfl) rfl) q1874) q1876
   have q1879 := Oom.fuse_left _ _ _ _ _ _ q1869 q1875 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1880 := Oom.fuse_left _ _ _ _ _ _ q1879 (Oom.L (shield 1000)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1881 := Oom.fuse_cancel _ _ _ _ _ _ q1880 q1870 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1882 := Oom.fuse_both _ _ _ _ _ _ q1881 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
   have q1883 := Oom.fuse_left _ _ _ _ _ _ q62 q669 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1884 := Oom.fuse_left _ _ _ _ _ _ q1883 q1875 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1885 := Oom.fuse_cancel _ _ _ _ _ _ q1884 (Oom.L (shield 1000)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1886 := Oom.fuse_both _ _ _ _ _ _ q1885 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1887 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
   have q1888 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.R0))
   let q1889 := Oom.L (Nat.clog 2 (2 ^ c.R0))
   have q1890 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1889 (Oom.dot (Int.ofNat 1) q669 Oom.dotZ))) q1888
   have q1891 := Oom.fuse_cancel _ _ _ _ _ _ q62 q669 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1892 := Oom.fuse_cancel _ _ _ _ _ _ q1891 q1889 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1893 := Oom.fuse_both _ _ _ _ _ _ q1892 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1894 := Oom.fuse_pos _ _ _ _ _ _ q1893 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1890
   have q1895 := Oom.fuse_left _ _ _ _ _ _ q1869 q1889 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1896 := Oom.fuse_cancel _ _ _ _ _ _ q1895 q1875 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1897 := Oom.fuse_both _ _ _ _ _ _ q1896 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1898 := Oom.fuse_neg _ _ _ _ _ _ q1897 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1894
   have q1899 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1875 (Oom.dot (Int.ofNat 1) q1889 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1887) q1898
   have q1900 := Oom.fuse_cancel _ _ _ _ _ _ q1891 q1875 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1901 := Oom.fuse_both _ _ _ _ _ _ q1900 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1902 := Oom.fuse_pos _ _ _ _ _ _ q1901 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1899)
   have q1903 := Oom.fuse_pos _ _ _ _ _ _ q1886 rfl rfl rfl true _ q1902 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1000 (shield_eq 1000) 10 (@Eq.refl Bool true)))
   have q1904 := Oom.fuse_neg _ _ _ _ _ _ q1882 rfl rfl rfl false false q1903
   have q1905 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 129)
   have q1906 := Oom.fuse_cancel _ _ _ _ _ _ q1905 q644 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1907 := Oom.fuse_both _ _ _ _ _ _ q1906 Oom.dotU (Int.negSucc 69) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q1908 := Oom.fuse_pos _ _ _ _ _ _ q1907 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1580
   let q1910 := Oom.L (shield 1000000000000000000 * c.M)
   have q1912 := fun (q1909 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q669 (Oom.dot (Int.negSucc 0) q1910 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q1910 q669 _ _ rfl) q1909)
   have q1913 := Oom.fuse_right _ _ _ _ _ _ q56 q644 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1914 := Oom.fuse_left _ _ _ _ _ _ q1913 q1910 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1915 := Oom.fuse_cancel _ _ _ _ _ _ q1914 q669 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1916 := Oom.fuse_both _ _ _ _ _ _ q1915 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
   have q1921 := fun (q1917 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1910 (Oom.dot (Int.negSucc 0) q644 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))))) (q1918 : Oom.Miss false
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) (q1919 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q644 Oom.dotZ))) =>
     Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1910 _ _ _ (@Oom.Order.step _ _ _ q644 _ _ rfl) rfl) q1917) q1918 q1919
   have q1922 := Oom.fuse_cancel _ _ _ _ _ _ q1571 q644 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1923 := Oom.fuse_cancel _ _ _ _ _ _ q1922 q1910 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1924 := Oom.fuse_both _ _ _ _ _ _ q1923 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
   have q1925 := Oom.fuse_neg _ _ _ _ _ _ q1924 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1578
   have q1926 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 60)
   have q1927 := Oom.fuse_cancel _ _ _ _ _ _ q1926 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1928 := Oom.fuse_both _ _ _ _ _ _ q1927 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q1929 := Oom.fuse_pos _ _ _ _ _ _ q1928 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1577
   let q1930 := Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) q1910 (Oom.dot (Int.negSucc 0) q644 Oom.dotZ))
   have q1931 := Oom.FM.Forward.constImp (Oom.Miss false q1930) _ q1929
   have q1932 := Oom.fuse_cancel _ _ _ _ _ _ q1926 q644 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1933 := Oom.fuse_both _ _ _ _ _ _ q1932 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q1934 := Oom.fuse_pos _ _ _ _ _ _ q1933 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1580
   have q1935 := Oom.FM.Forward.constImp (Oom.Miss false q1930) _ q1934
   have q1936 := Oom.FM.Forward.lift3 _ _ _ _ q1921 q1925 q1931 q1935
   have q1937 := Oom.fuse_cancel _ _ _ _ _ _ q62 q644 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1938 := Oom.fuse_cancel _ _ _ _ _ _ q1937 q1910 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1939 := Oom.fuse_both _ _ _ _ _ _ q1938 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
   have q1940 := Oom.fuse_pos _ _ _ _ _ _ q1939 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1936)
   have q1941 := Oom.fuse_neg _ _ _ _ _ _ q1916 rfl rfl rfl false false q1940
   have q1942 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1912 q1941)
   have q1943 := Oom.fuse_right _ _ _ _ _ _ q62 q644 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1944 := Oom.fuse_cancel _ _ _ _ _ _ q1943 q669 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1945 := Oom.fuse_both _ _ _ _ _ _ q1944 Oom.dotU (Int.negSucc 10) (Int.negSucc 58) (Int.negSucc 69) rfl
   have q1946 := Oom.fuse_pos _ _ _ _ _ _ q1945 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1908 q1942
   have q1947 := Oom.fuse_cancel _ _ _ _ _ _ q1869 q1870 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1948 := Oom.fuse_both _ _ _ _ _ _ q1947 Oom.dotU (Int.negSucc 0) (Int.ofNat 10) (Int.negSucc 10) rfl
   have q1949 := Oom.fuse_neg _ _ _ _ _ _ q1948 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1946
   have q1950 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1878 q1904 q1949)
   have q1951 := Oom.fuse_cancel _ _ _ _ _ _ q1891 q1870 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1952 := Oom.fuse_both _ _ _ _ _ _ q1951 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) rfl
   have q1953 := Oom.fuse_pos _ _ _ _ _ _ q1952 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1950
   have q1954 := Oom.fuse_neg _ _ _ _ _ _ q1873 rfl rfl rfl false false q1953
   have q1955 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1843 (Oom.dot (Int.ofNat 1) q1870 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1842 _ (@Oom.C.pow _ _)) q1954
   let q1957 := Nat.clog 2 f.w + q1842
   let q1958 := Oom.L q1957
   let q1959 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q1958 q1407)
   have q1974 := Oom.fuse_left _ _ _ _ _ _ q1792 q1804 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1975 := Oom.fuse_cancel _ _ _ _ _ _ q1974 q1958 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1976 := Oom.fuse_both _ _ _ _ _ _ q1975 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q1978 := Oom.fuse_left _ _ _ _ _ _ q1792 q1843 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1979 := Oom.fuse_cancel _ _ _ _ _ _ q1978 q1958 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1980 := Oom.fuse_both _ _ _ _ _ _ q1979 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q1983 := fun (q1956 : Oom.Miss true q546 → Oom.Miss true q720 → Oom.Miss true q722 → Oom.Miss true q934 → Oom.Miss true q1404 → Oom.Miss true q1406 → Oom.Miss true q1408 → Oom.Miss true q1959 → False) (q1960 : Oom.Miss false
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1958 (Oom.dot (Int.ofNat 1) q1804 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1958 (Oom.dot (Int.ofNat 1) q1843 Oom.dotZ))) → False)
     (q1961 : Oom.Miss true q546) (q1962 : Oom.Miss true q720) (q1963 : Oom.Miss true q722) (q1964 : Oom.Miss true q934) (q1965 : Oom.Miss true q1404) (q1966 : Oom.Miss true q1406) (q1967 : Oom.Miss true q1408) (q1968 : Oom.Miss true q1808)
     (q1969 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1843 q1407))) => have q1972 := (fun (q1970 : Oom.Miss true q1959) => q1956 q1961 q1962 q1963 q1964 q1965 q1966 q1967 q1970 :); have q1982 := (fun
     (q1973 : Oom.Holds true q1959) => have q1977 := (Oom.fuse_pos _ _ _ _ _ _ q1976 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1968 q1973 :); have q1981 := (Oom.fuse_pos _ _ _ _ _ _ q1980 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1969 q1973 :); (q1960 q1977 q1981 :) :); (Oom.pivot _ _ q1972 q1982 :)
   let q1985 := Oom.L (Nat.clog 2 (spool f))
   let q1986 := Oom.dot (Int.ofNat 1) q1958 Oom.dotZ
   let q1987 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1985 q1986)
   let q1989 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q1985 q1407)
   have q2001 := Oom.fuse_right _ _ _ _ _ _ q1667 q1958 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2002 := Oom.fuse_cancel _ _ _ _ _ _ q2001 q1985 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2003 := Oom.fuse_both _ _ _ _ _ _ q2002 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2007 := fun (q1984 : Oom.Miss false q1987 → False)
     (q1988 : Oom.Miss true q546 → Oom.Miss true q720 → Oom.Miss true q722 → Oom.Miss true q934 → Oom.Miss true q1404 → Oom.Miss true q1406 → Oom.Miss true q1408 → Oom.Miss true q1989 → False) (q1990 : Oom.Miss true q546)
     (q1991 : Oom.Miss true q720) (q1992 : Oom.Miss true q722) (q1993 : Oom.Miss true q934) (q1994 : Oom.Miss true q1404) (q1995 : Oom.Miss true q1406) (q1996 : Oom.Miss true q1408) (q1997 : Oom.Miss true q1959) => have q1999 := (fun
     (q1998 : Oom.Miss false q1987) => q1984 q1998 :); have q2006 := (fun (q2000 : Oom.Holds false q1987) => have q2004 := (Oom.fuse_pos _ _ _ _ _ _ q2003 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1997 q2000 :);
     (q1988 q1990 q1991 q1992 q1993 q1994 q1995 q1996 q2004 :) :); (Oom.pivot _ _ q1999 q2006 :)
   have q2008 := Oom.fuse_right _ _ _ _ _ _ q56 q1958 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q2009 := Oom.L (Nat.clog 2 q1197)
   have q2010 := Oom.fuse_left _ _ _ _ _ _ q2008 q2009 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2011 := Oom.fuse_cancel _ _ _ _ _ _ q2010 q1985 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2012 := Oom.fuse_both _ _ _ _ _ _ q2011 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2013 := Oom.fuse_cancel _ _ _ _ _ _ q62 q1958 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2014 := Oom.fuse_cancel _ _ _ _ _ _ q2013 q2009 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2015 := Oom.fuse_both _ _ _ _ _ _ q2014 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2016 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2009 q1986)) (@Oom.Laws.L_leRow _ q1957 (@Oom.C.mul _ q1196))
   have q2017 := Oom.fuse_pos _ _ _ _ _ _ q2015 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2016
   have q2018 := Oom.fuse_neg _ _ _ _ _ _ q2012 rfl rfl rfl false false q2017
   have q2019 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1985 (Oom.dot (Int.ofNat 1) q2009 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.Push.cLog _ q1197 (@Oom.eq_le _ q1197
     (@Eq.refl ℕ q1197)))) q2018
   let q2022 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) q1407
   have q2036 := fun (q2020 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ)) → False)
     (q2021 : Oom.Miss true q546 → Oom.Miss true q720 → Oom.Miss true q722 → Oom.Miss true q934 → Oom.Miss true q1404 → Oom.Miss true q1406 → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU q2022) → Oom.Miss true q1989 → False)
     (q2023 : Oom.Miss true q546) (q2024 : Oom.Miss true q720) (q2025 : Oom.Miss true q722) (q2026 : Oom.Miss true q934) (q2027 : Oom.Miss true q1404) (q2028 : Oom.Miss true q1406) (q2029 : Oom.Miss true q1408)
     (q2030 : Oom.Miss true q1989) => have q2032 := (fun (q2031 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) => q2020 q2031 :); have q2035 := (fun (q2033 : Oom.Holds false
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) => q2021 q2023 q2024 q2025 q2026 q2027 q2028 (@Oom.fuse_pos _ _ _ _ _ q1408 (@Oom.fuse_both _ _ _ q2022 _ q1407
     (@Oom.fuse_cancel _ _ _ q1407 _ q1407 q1667 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2029 q2033) q2030 :); (Oom.pivot _ _ q2032 q2035 :)
   have q2037 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
   have q2038 := Oom.fuse_left _ _ _ _ _ _ q56 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2039 := Oom.fuse_cancel _ _ _ _ _ _ q2038 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2040 := Oom.fuse_both _ _ _ _ _ _ q2039 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2041 := Oom.fuse_cancel _ _ _ _ _ _ q62 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2042 := Oom.fuse_both _ _ _ _ _ _ q2041 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q2043 := Oom.fuse_pos _ _ _ _ _ _ q2042 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q2044 := Oom.fuse_neg _ _ _ _ _ _ q2040 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2043
   have q2045 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q2037)) q2044
   let q2047 := Oom.dot (Int.ofNat 3) Oom.dotU q2022
   let q2048 := max (Nat.clog 2 (spool f)) (Nat.clog 2 1)
   let q2049 := Oom.L q2048
   let q2050 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2049 q1407)
   have q2065 := Oom.fuse_left _ _ _ _ _ _ q1792 q1985 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2066 := Oom.fuse_cancel _ _ _ _ _ _ q2065 q2049 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2067 := Oom.fuse_both _ _ _ _ _ _ q2066 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2069 := Oom.fuse_left _ _ _ _ _ _ q1792 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2070 := Oom.fuse_cancel _ _ _ _ _ _ q2069 q2049 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2071 := Oom.fuse_both _ _ _ _ _ _ q2070 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2074 := fun (q2046 : Oom.Miss true q546 → Oom.Miss true q720 → Oom.Miss true q722 → Oom.Miss true q934 → Oom.Miss true q1404 → Oom.Miss true q1406 → Oom.Miss true q2047 → Oom.Miss true q2050 → False) (q2051 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2049 (Oom.dot (Int.ofNat 1) q1985 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2049 (Oom.dot (Int.ofNat 1) (Oom.L
     (Nat.clog 2 1)) Oom.dotZ))) → False) (q2052 : Oom.Miss true q546) (q2053 : Oom.Miss true q720) (q2054 : Oom.Miss true q722) (q2055 : Oom.Miss true q934) (q2056 : Oom.Miss true q1404) (q2057 : Oom.Miss true q1406) (q2058 : Oom.Miss true
     (Oom.dot (Int.ofNat 4) Oom.dotU q2022)) (q2059 : Oom.Miss true q1989) => have q2061 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 4) q2022 rfl q2058 :); have q2063 := (fun (q2060 : Oom.Miss true q2050) =>
     q2046 q2052 q2053 q2054 q2055 q2056 q2057 q2061 q2060 :); have q2073 := (fun (q2064 : Oom.Holds true q2050) => have q2068 := (Oom.fuse_pos _ _ _ _ _ _ q2067 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q2059 q2064 :); have q2072 := (Oom.fuse_pos _ _ _ _ _ _ q2071 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2058 q2064 :); (q2051 q2068 q2072 :) :); (Oom.pivot _ _ q2063 q2073 :)
   let q2076 := q2048 + 1
   let q2077 := Oom.L q2076
   let q2078 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2077 q1407)
   let q2079 := Oom.dot (Int.ofNat 3) Oom.dotU q1405
   have q2094 := Oom.fuse_left _ _ _ _ _ _ q1792 q2049 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2095 := Oom.fuse_cancel _ _ _ _ _ _ q2094 q2077 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2096 := Oom.fuse_both _ _ _ _ _ _ q2095 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2098 := Oom.fuse_left _ _ _ _ _ _ q1788 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2099 := Oom.fuse_right _ _ _ _ _ _ q2098 q717 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2100 := Oom.fuse_right _ _ _ _ _ _ q2099 q930 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2101 := Oom.fuse_right _ _ _ _ _ _ q2100 q1019 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2102 := Oom.fuse_right _ _ _ _ _ _ q2101 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2103 := Oom.fuse_cancel _ _ _ _ _ _ q2102 q2077 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2104 := Oom.fuse_both _ _ _ _ _ _ q2103 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) rfl
   have q2107 := fun (q2075 : Oom.Miss true q546 → Oom.Miss true q720 → Oom.Miss true q722 → Oom.Miss true q934 → Oom.Miss true q1404 → Oom.Miss true q2078 → Oom.Miss true q2079 → Oom.Miss true q2047 → False) (q2080 : Oom.Miss false
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2077 (Oom.dot (Int.ofNat 1) q2049 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2077 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → False) (q2081 : Oom.Miss true q546) (q2082 : Oom.Miss true q720) (q2083 : Oom.Miss true q722) (q2084 : Oom.Miss true q934) (q2085 : Oom.Miss true q1404) (q2086 : Oom.Miss true q1406)
     (q2087 : Oom.Miss true q2047) (q2088 : Oom.Miss true q2050) => have q2090 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 4) q1405 rfl q2086 :); have q2092 := (fun (q2089 : Oom.Miss true q2078) =>
     q2075 q2081 q2082 q2083 q2084 q2085 q2089 q2090 q2087 :); have q2106 := (fun (q2093 : Oom.Holds true q2078) => have q2097 := (Oom.fuse_pos _ _ _ _ _ _ q2096 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q2088 q2093 :); have q2105 := (Oom.fuse_pos _ _ _ _ _ _ q2104 rfl rfl rfl false _ q2086 q2093 :); (q2080 q2097 q2105 :) :); (Oom.pivot _ _ q2092 q2106 :)
   let q2109 := Nat.clog 2 q14
   let q2110 := Oom.L q2109
   let q2111 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2110 (Oom.dot (Int.ofNat 1) q2077 Oom.dotZ))
   let q2113 := Oom.dot (Int.ofNat 1) q2110 q1407
   have q2125 := Oom.fuse_right _ _ _ _ _ _ q1667 q2077 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2126 := Oom.fuse_cancel _ _ _ _ _ _ q2125 q2110 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2127 := Oom.fuse_both _ _ _ _ _ _ q2126 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q2131 := fun (q2108 : Oom.Miss false q2111 → False) (q2112 : Oom.Miss true q546 → Oom.Miss true q720 → Oom.Miss true q722 → Oom.Miss true q934 → Oom.Miss true q1404 → Oom.Miss true (Oom.dot
     (Int.ofNat 3) Oom.dotU q2113) → Oom.Miss true q2079 → Oom.Miss true q2047 → False) (q2114 : Oom.Miss true q546) (q2115 : Oom.Miss true q720) (q2116 : Oom.Miss true q722) (q2117 : Oom.Miss true q934) (q2118 : Oom.Miss true q1404)
     (q2119 : Oom.Miss true q2078) (q2120 : Oom.Miss true q2079) (q2121 : Oom.Miss true q2047) => have q2123 := (fun (q2122 : Oom.Miss false q2111) => q2108 q2122 :); have q2130 := (fun (q2124 : Oom.Holds false q2111) =>
     have q2128 := (Oom.fuse_pos _ _ _ _ _ _ q2127 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2119 q2124 :); (q2112 q2114 q2115 q2116 q2117 q2118 q2128 q2120 q2121 :) :); (Oom.pivot _ _ q2123 q2130 :)
   let q2133 := Oom.dot (Int.ofNat 2) Oom.dotU q2113
   let q2134 := max q2109 (Nat.clog 2 1)
   let q2135 := Oom.L q2134
   let q2136 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2135 q1407)
   have q2151 := Oom.fuse_left _ _ _ _ _ _ q1792 q2110 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2152 := Oom.fuse_cancel _ _ _ _ _ _ q2151 q2135 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2153 := Oom.fuse_both _ _ _ _ _ _ q2152 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q2157 := fun (q2132 : Oom.Miss true q546 → Oom.Miss true q720 → Oom.Miss true q722 → Oom.Miss true q934 → Oom.Miss true q1404 → Oom.Miss true q2133 → Oom.Miss true q2136 → Oom.Miss true q2079 → False) (q2137 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2135 (Oom.dot (Int.ofNat 1) q2110 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2135 (Oom.dot (Int.ofNat 1) (Oom.L
     (Nat.clog 2 1)) Oom.dotZ))) → False) (q2138 : Oom.Miss true q546) (q2139 : Oom.Miss true q720) (q2140 : Oom.Miss true q722) (q2141 : Oom.Miss true q934) (q2142 : Oom.Miss true q1404) (q2143 : Oom.Miss true (Oom.dot
     (Int.ofNat 3) Oom.dotU q2113)) (q2144 : Oom.Miss true q2079) (q2145 : Oom.Miss true q2047) => have q2147 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 3) q2113 rfl q2143 :); have q2149 := (fun (q2146 : Oom.Miss true q2136) =>
     q2132 q2138 q2139 q2140 q2141 q2142 q2147 q2146 q2144 :); have q2156 := (fun (q2150 : Oom.Holds true q2136) => have q2154 := (Oom.fuse_pos _ _ _ _ _ _ q2153 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q2143 q2150 :); (q2137 q2154 (@Oom.fuse_pos _ _ _ _ q2136 q2047 (@Oom.fuse_both _ _ _ _ _ q2022 (@Oom.fuse_cancel _ _ _ _ q1407 q2022 q2069 q2135 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
     (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2145 q2150) :) :); (Oom.pivot _ _ q2149 q2156 :)
   let q2159 := q2134 + 1
   let q2160 := Oom.L q2159
   let q2161 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2160 q1407)
   have q2174 := Oom.fuse_left _ _ _ _ _ _ q1792 q2135 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2175 := Oom.fuse_cancel _ _ _ _ _ _ q2174 q2160 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2176 := Oom.fuse_both _ _ _ _ _ _ q2175 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q2180 := fun (q2158 : Oom.Miss true q546 → Oom.Miss true q720 → Oom.Miss true q722 → Oom.Miss true q934 → Oom.Miss true q1404 → Oom.Miss true q2133 → Oom.Miss true q2161 → False) (q2162 : Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2160 (Oom.dot (Int.ofNat 1) q2135 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2160 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False)
     (q2163 : Oom.Miss true q546) (q2164 : Oom.Miss true q720) (q2165 : Oom.Miss true q722) (q2166 : Oom.Miss true q934) (q2167 : Oom.Miss true q1404) (q2168 : Oom.Miss true q2133) (q2169 : Oom.Miss true q2136)
     (q2170 : Oom.Miss true q2079) => have q2172 := (fun (q2171 : Oom.Miss true q2161) => q2158 q2163 q2164 q2165 q2166 q2167 q2168 q2171 :); have q2179 := (fun (q2173 : Oom.Holds true q2161) => have q2177 := (Oom.fuse_pos _ _ _ _ _ _ q2176
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2169 q2173 :); (q2162 q2177 (@Oom.fuse_pos _ _ _ _ q2161 q2079 (@Oom.fuse_both _ _ _ _ _ q1405 (@Oom.fuse_cancel _ _ _ _ q1407 q1405 q2102 q2160 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2170 q2173) :) :); (Oom.pivot _ _ q2172 q2179 :)
   let q2182 := Nat.clog 2 (q14 + 1)
   let q2183 := Oom.L q2182
   let q2184 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2183 (Oom.dot (Int.ofNat 1) q2160 Oom.dotZ))
   have q2196 := Oom.fuse_right _ _ _ _ _ _ q1667 q2160 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2197 := Oom.fuse_cancel _ _ _ _ _ _ q2196 q2183 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2198 := Oom.fuse_both _ _ _ _ _ _ q2197 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q2201 := fun (q2181 : Oom.Miss false q2184 → False) (q2185 : Oom.Miss true q546 → Oom.Miss true q720 → Oom.Miss true q722 → Oom.Miss true q934 → Oom.Miss true q1404 → Oom.Miss true q2133 → Oom.Miss true (Oom.dot
     (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2183 q1407)) → False) (q2186 : Oom.Miss true q546) (q2187 : Oom.Miss true q720) (q2188 : Oom.Miss true q722) (q2189 : Oom.Miss true q934) (q2190 : Oom.Miss true q1404)
     (q2191 : Oom.Miss true q2133) (q2192 : Oom.Miss true q2161) => have q2194 := (fun (q2193 : Oom.Miss false q2184) => q2181 q2193 :); have q2200 := (fun (q2195 : Oom.Holds false q2184) => have q2199 := (Oom.fuse_pos _ _ _ _ _ _ q2198
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2192 q2195 :); (q2185 q2186 q2187 q2188 q2189 q2190 q2191 q2199 :) :); (Oom.pivot _ _ q2194 q2200 :)
   let q2203 := max q2109 q2182
   let q2204 := Oom.L q2203
   let q2205 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2204 q1407)
   have q2217 := Oom.fuse_left _ _ _ _ _ _ q1792 q2183 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2218 := Oom.fuse_cancel _ _ _ _ _ _ q2217 q2204 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2219 := Oom.fuse_both _ _ _ _ _ _ q2218 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q2223 := fun (q2202 : Oom.Miss true q546 → Oom.Miss true q720 → Oom.Miss true q722 → Oom.Miss true q934 → Oom.Miss true q2205 → Oom.Miss true q1404 → False) (q2206 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2204 (Oom.dot (Int.ofNat 1) q2110 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2204 (Oom.dot (Int.ofNat 1) q2183 Oom.dotZ))) → False) (q2207 : Oom.Miss true q546)
     (q2208 : Oom.Miss true q720) (q2209 : Oom.Miss true q722) (q2210 : Oom.Miss true q934) (q2211 : Oom.Miss true q1404) (q2212 : Oom.Miss true q2133) (q2213 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
     (Int.ofNat 1) q2183 q1407))) => have q2215 := (fun (q2214 : Oom.Miss true q2205) => q2202 q2207 q2208 q2209 q2210 q2214 q2211 :); have q2222 := (fun (q2216 : Oom.Holds true q2205) => have q2220 := (Oom.fuse_pos _ _ _ _ _ _ q2219
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2213 q2216 :); (q2206 (@Oom.fuse_pos _ _ _ _ q2205 q2133 (@Oom.fuse_both _ _ _ _ _ q2113 (@Oom.fuse_cancel _ _ _ _ q1407 q2113 q2151 q2204 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2212 q2216) q2220 :) :); (Oom.pivot _ _ q2215 q2222 :)
   let q2225 := 16 * q2203
   let q2226 := Oom.L q2225
   let q2227 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2226 q1022)
   have q2238 := Oom.fuse_left _ _ _ _ _ _ q1791 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2239 := Oom.fuse_left _ _ _ _ _ _ q2238 q2204 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2240 := Oom.fuse_cancel _ _ _ _ _ _ q2239 q2226 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2241 := Oom.fuse_both _ _ _ _ _ _ q2240 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q2245 := fun (q2224 : Oom.Miss true q546 → Oom.Miss true q720 → Oom.Miss true q722 → Oom.Miss true q2227 → Oom.Miss true q934 → False) (q2228 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2226 (Oom.dot
     (Int.ofNat 1) q2204 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2226 Oom.dotZ)) → False) (q2229 : Oom.Miss true q546) (q2230 : Oom.Miss true q720)
     (q2231 : Oom.Miss true q722) (q2232 : Oom.Miss true q934) (q2233 : Oom.Miss true q2205) (q2234 : Oom.Miss true q1404) => have q2236 := (fun (q2235 : Oom.Miss true q2227) => q2224 q2229 q2230 q2231 q2235 q2232 :); have q2244 := (fun
     (q2237 : Oom.Holds true q2227) => have q2242 := (Oom.fuse_pos _ _ _ _ _ _ q2241 rfl rfl rfl false _ q2233 q2237 :); (q2228 q2242 (@Oom.fuse_pos _ _ _ _ q2227 q1404 (@Oom.fuse_both _ _ _ _ _ q1022
     (@Oom.fuse_cancel _ _ _ _ q1022 q1022 q1791 q2226 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2234 q2237) :) :); (Oom.pivot _ _ q2236 q2244 :)
   let q2247 := 0 + (0 + 0 + 0) + q2225
   let q2248 := Oom.L q2247
   let q2249 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2248 (Oom.dot (Int.ofNat 1) q2226 Oom.dotZ))
   have q2259 := Oom.fuse_right _ _ _ _ _ _ q1435 q2226 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2260 := Oom.fuse_cancel _ _ _ _ _ _ q2259 q2248 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2261 := Oom.fuse_both _ _ _ _ _ _ q2260 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q2264 := fun (q2246 : Oom.Miss false q2249 → False) (q2250 : Oom.Miss true q546 → Oom.Miss true q720 → Oom.Miss true q722 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
     (Int.ofNat 1) q2248 q1022)) → Oom.Miss true q934 → False) (q2251 : Oom.Miss true q546) (q2252 : Oom.Miss true q720) (q2253 : Oom.Miss true q722) (q2254 : Oom.Miss true q2227) (q2255 : Oom.Miss true q934) => have q2257 := (fun
     (q2256 : Oom.Miss false q2249) => q2246 q2256 :); have q2263 := (fun (q2258 : Oom.Holds false q2249) => have q2262 := (Oom.fuse_pos _ _ _ _ _ _ q2261 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2254 q2258 :);
     (q2250 q2251 q2252 q2253 q2262 q2255 :) :); (Oom.pivot _ _ q2257 q2263 :)
   have q2265 := And.right (And.right (@Oom.Laws.L_add_up _ q2225 q2247 rfl))
   have q2266 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + (0 + 0 + 0)))
   have q2267 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0)))
   have q2268 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
   have q2269 := Oom.fuse_both _ _ _ _ _ _ q2041 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2270 := Oom.fuse_pos _ _ _ _ _ _ q2269 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q2271 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q2270
   have q2272 := Oom.fuse_cancel _ _ _ _ _ _ q2038 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2273 := Oom.fuse_both _ _ _ _ _ _ q2272 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2274 := Oom.fuse_neg _ _ _ _ _ _ q2273 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2043
   have q2275 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q2268) q2274 q2271
   have q2276 := Oom.fuse_cancel _ _ _ _ _ _ q62 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2277 := Oom.fuse_both _ _ _ _ _ _ q2276 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2278 := Oom.fuse_pos _ _ _ _ _ _ q2277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2275)
   have q2279 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) Oom.dotZ))) _ q2278
   have q2280 := Oom.fuse_cancel _ _ _ _ _ _ q2038 (Oom.L (0 + 0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2281 := Oom.fuse_both _ _ _ _ _ _ q2280 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2282 := Oom.fuse_neg _ _ _ _ _ _ q2281 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2043
   have q2283 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q2267) q2282 q2279
   have q2284 := Oom.fuse_cancel _ _ _ _ _ _ q62 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2285 := Oom.fuse_both _ _ _ _ _ _ q2284 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2286 := Oom.fuse_pos _ _ _ _ _ _ q2285 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2283)
   have q2287 := Oom.fuse_left _ _ _ _ _ _ q56 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2288 := Oom.fuse_cancel _ _ _ _ _ _ q2287 (Oom.L (0 + (0 + 0 + 0))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2289 := Oom.fuse_both _ _ _ _ _ _ q2288 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2290 := Oom.fuse_neg _ _ _ _ _ _ q2289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2286
   have q2291 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + (0 + 0 + 0))) (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0 + 0)) Oom.dotZ)))) _ _ (And.right (And.right q2266)) q2290
     (@Oom.FM.Forward.constImp _ _ q2270)
   have q2292 := Oom.fuse_cancel _ _ _ _ _ _ q62 (Oom.L (0 + (0 + 0 + 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2293 := Oom.fuse_both _ _ _ _ _ _ q2292 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2294 := Oom.fuse_pos _ _ _ _ _ _ q2293 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2291)
   have q2295 := Oom.FM.Forward.constImp (Oom.Miss false q2249) _ q2294
   have q2296 := Oom.FM.Forward.lift2 (Oom.Miss false q2249) _ _ q2265 (@Oom.FM.Forward.trivialImp _) q2295
   let q2298 := q1018 * q2247
   let q2299 := Oom.L q2298
   let q2300 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2299 q933)
   have q2310 := Oom.fuse_left _ _ _ _ _ _ q1790 q1019 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2311 := Oom.fuse_left _ _ _ _ _ _ q2310 q2248 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2312 := Oom.fuse_cancel _ _ _ _ _ _ q2311 q2299 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2313 := Oom.fuse_both _ _ _ _ _ _ q2312 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q2317 := fun (q2297 : Oom.Miss true q546 → Oom.Miss true q720 → Oom.Miss true q2300 → Oom.Miss true q722 → False) (q2301 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2299 (Oom.dot (Int.ofNat 1) q2248
     (Oom.dot (Int.ofNat 1) q1019 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2299 Oom.dotZ)) → False) (q2302 : Oom.Miss true q546) (q2303 : Oom.Miss true q720) (q2304 : Oom.Miss true q722)
     (q2305 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2248 q1022))) (q2306 : Oom.Miss true q934) => have q2308 := (fun (q2307 : Oom.Miss true q2300) => q2297 q2302 q2303 q2307 q2304 :); have q2316 := (fun
     (q2309 : Oom.Holds true q2300) => have q2314 := (Oom.fuse_pos _ _ _ _ _ _ q2313 rfl rfl rfl false _ q2305 q2309 :); (q2301 q2314 (@Oom.fuse_pos _ _ _ _ q2300 q934 (@Oom.fuse_both _ _ _ _ _ q933
     (@Oom.fuse_cancel _ _ _ _ q933 q933 q1790 q2299 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2306 q2309) :) :); (Oom.pivot _ _ q2308 q2316 :)
   let q2319 := q2298 + q15
   let q2320 := Oom.L q2319
   let q2321 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2320 (Oom.dot (Int.ofNat 1) q2299 Oom.dotZ))
   have q2330 := Oom.fuse_right _ _ _ _ _ _ q1434 q2299 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2331 := Oom.fuse_cancel _ _ _ _ _ _ q2330 q2320 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2332 := Oom.fuse_both _ _ _ _ _ _ q2331 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q2335 := fun (q2318 : Oom.Miss false q2321 → False) (q2322 : Oom.Miss true q546 → Oom.Miss true q720 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2320 q933)) → Oom.Miss true q722 → False)
     (q2323 : Oom.Miss true q546) (q2324 : Oom.Miss true q720) (q2325 : Oom.Miss true q2300) (q2326 : Oom.Miss true q722) => have q2328 := (fun (q2327 : Oom.Miss false q2321) => q2318 q2327 :); have q2334 := (fun
     (q2329 : Oom.Holds false q2321) => have q2333 := (Oom.fuse_pos _ _ _ _ _ _ q2332 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2325 q2329 :); (q2322 q2323 q2324 q2333 q2326 :) :); (Oom.pivot _ _ q2328 q2334 :)
   have q2336 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q2319))
   have q2337 := @Eq.refl ℕ (@Finset.sum ((Fin q10 × q9.Site) × Fin (spool f)) ℕ _ (@Finset.univ ((Fin q10 × q9.Site) × Fin (spool f)) (Fintype.ofFinite ((Fin q10 × q9.Site) × Fin (spool f)))) (fun i => 0))
   let q2338 := q1018 * peak fun (i : (Fin q10 × q9.Site) × Fin (spool f)) => OfNat.ofNat (nat_lit 0)
   have q2339 := And.right (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q2338))
   have q2341 := fun (q2340 : (Fin q10 × q9.Site) × Fin (spool f)) => Nat.le_refl 0
   let q2342 := Oom.L (peak fun (i : (Fin q10 × q9.Site) × Fin (spool f)) => OfNat.ofNat (nat_lit 0))
   have q2343 := Oom.fuse_cancel _ _ _ _ _ _ q2038 q2342 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2344 := Oom.fuse_both _ _ _ _ _ _ q2343 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2345 := Oom.fuse_neg _ _ _ _ _ _ q2344 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2043
   have q2346 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q2342 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
     (peak_le q2341)) q2345
   have q2347 := Oom.fuse_cancel _ _ _ _ _ _ q62 q2342 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2348 := Oom.fuse_both _ _ _ _ _ _ q2347 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2349 := Oom.fuse_pos _ _ _ _ _ _ q2348 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2346)
   let q2350 := Oom.L q2338
   let q2351 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2350 Oom.dotZ)
   have q2352 := Oom.FM.Forward.constImp (Oom.Miss false q2351) _ q2349
   have q2353 := Oom.FM.Forward.lift2 (Oom.Miss false q2351) _ _ (And.right q2339) (@Oom.FM.Forward.trivialImp _) q2352
   have q2354 := Oom.fuse_cancel _ _ _ _ _ _ q62 q2350 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2355 := Oom.fuse_both _ _ _ _ _ _ q2354 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q2356 := Oom.fuse_pos _ _ _ _ _ _ q2355 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2353)
   have q2357 := Oom.fuse_left _ _ _ _ _ _ q56 q2350 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q2358 := @Oom.L (@Finset.sum ((Fin q10 × q9.Site) × Fin (spool f)) ℕ _ (@Finset.univ ((Fin q10 × q9.Site) × Fin (spool f)) (Fintype.ofFinite ((Fin q10 × q9.Site) × Fin (spool f)))) (fun i => 0))
   have q2359 := Oom.fuse_cancel _ _ _ _ _ _ q2357 q2358 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2360 := Oom.fuse_both _ _ _ _ _ _ q2359 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2361 := Oom.fuse_neg _ _ _ _ _ _ q2360 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2356
   have q2362 := @Oom.sum_bound ((Fin q10 × q9.Site) × Fin (spool f)) (Fintype.ofFinite ((Fin q10 × q9.Site) × Fin (spool f))) (fun i => 0)
   have q2363 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2358 (Oom.dot (Int.ofNat 1) q2350 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2362) q2361
   have q2364 := Oom.fuse_cancel _ _ _ _ _ _ q62 q2358 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2365 := Oom.fuse_both _ _ _ _ _ _ q2364 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q2366 := Oom.fuse_pos _ _ _ _ _ _ q2365 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2363)
   have q2367 := Oom.fuse_left _ _ _ _ _ _ q56 q2358 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q2368 := Oom.L q15
   have q2369 := Oom.fuse_cancel _ _ _ _ _ _ q2367 q2368 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2370 := Oom.fuse_both _ _ _ _ _ _ q2369 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2371 := Oom.fuse_neg _ _ _ _ _ _ q2370 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2366
   have q2372 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2368 (Oom.dot (Int.ofNat 1) q2358 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le q15 _ q2337)) q2371
   have q2373 := Oom.fuse_cancel _ _ _ _ _ _ q62 q2368 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2374 := Oom.fuse_both _ _ _ _ _ _ q2373 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2375 := Oom.fuse_pos _ _ _ _ _ _ q2374 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2372)
   have q2376 := Oom.FM.Forward.constImp (Oom.Miss false q2321) _ q2375
   have q2377 := Oom.FM.Forward.lift2 (Oom.Miss false q2321) _ _ (And.left q2336) (@Oom.FM.Forward.trivialImp _) q2376
   let q2379 := Nat.card (Fin f.b) * q2319
   let q2380 := Oom.L q2379
   let q2381 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2380 q721)
   have q2390 := Oom.fuse_left _ _ _ _ _ _ q1789 q930 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2391 := Oom.fuse_left _ _ _ _ _ _ q2390 q2320 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2392 := Oom.fuse_cancel _ _ _ _ _ _ q2391 q2380 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2393 := Oom.fuse_both _ _ _ _ _ _ q2392 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q2397 := fun (q2378 : Oom.Miss true q546 → Oom.Miss true q2381 → Oom.Miss true q720 → False) (q2382 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2380 (Oom.dot (Int.ofNat 1) q2320 (Oom.dot
     (Int.ofNat 1) q930 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2380 Oom.dotZ)) → False) (q2383 : Oom.Miss true q546) (q2384 : Oom.Miss true q720) (q2385 : Oom.Miss true (Oom.dot
     (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2320 q933))) (q2386 : Oom.Miss true q722) => have q2388 := (fun (q2387 : Oom.Miss true q2381) => q2378 q2383 q2387 q2384 :); have q2396 := (fun (q2389 : Oom.Holds true q2381) =>
     have q2394 := (Oom.fuse_pos _ _ _ _ _ _ q2393 rfl rfl rfl false _ q2385 q2389 :); (q2382 q2394 (@Oom.fuse_pos _ _ _ _ q2381 q722 (@Oom.fuse_both _ _ _ _ _ q721 (@Oom.fuse_cancel _ _ _ _ q721 q721 q1789 q2380 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2386 q2389) :) :); (Oom.pivot _ _ q2388 q2396 :)
   let q2399 := q2379 + 0
   let q2400 := q2379 + q2399
   let q2401 := 0 + q2400
   let q2402 := Oom.L q2401
   let q2403 := Oom.dot (Int.ofNat 1) q2380 Oom.dotZ
   let q2404 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2402 q2403)
   let q2406 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q2402 q721)
   have q2413 := Oom.fuse_right _ _ _ _ _ _ q1433 q2380 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2414 := Oom.fuse_cancel _ _ _ _ _ _ q2413 q2402 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2415 := Oom.fuse_both _ _ _ _ _ _ q2414 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q2418 := fun (q2398 : Oom.Miss false q2404 → False) (q2405 : Oom.Miss true q546 → Oom.Miss true q2406 → Oom.Miss true q720 → False) (q2407 : Oom.Miss true q546) (q2408 : Oom.Miss true q2381) (q2409 : Oom.Miss true q720) =>
     have q2411 := (fun (q2410 : Oom.Miss false q2404) => q2398 q2410 :); have q2417 := (fun (q2412 : Oom.Holds false q2404) => have q2416 := (Oom.fuse_pos _ _ _ _ _ _ q2415 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q2408 q2412 :); (q2405 q2407 q2416 q2409 :) :); (Oom.pivot _ _ q2411 q2417 :)
   have q2419 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q2401))
   have q2420 := Oom.fuse_right _ _ _ _ _ _ q56 q2380 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q2421 := Oom.L q2400
   have q2422 := Oom.fuse_left _ _ _ _ _ _ q2420 q2421 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2423 := Oom.fuse_cancel _ _ _ _ _ _ q2422 q2402 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2424 := Oom.fuse_both _ _ _ _ _ _ q2423 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2425 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q2400))
   have q2426 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q2399))
   let q2427 := Oom.L q2399
   let q2428 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2427 q2403)
   have q2429 := Oom.FM.Forward.lift2 (Oom.Miss false q2428) _ _ (And.left q2426) (@Oom.FM.Forward.trivialImp _) (@Oom.FM.Forward.constImp _ _ q2270)
   have q2430 := Oom.fuse_cancel _ _ _ _ _ _ q62 q2380 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2431 := Oom.fuse_cancel _ _ _ _ _ _ q2430 q2427 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2432 := Oom.fuse_both _ _ _ _ _ _ q2431 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2433 := Oom.fuse_pos _ _ _ _ _ _ q2432 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2429)
   have q2434 := Oom.fuse_left _ _ _ _ _ _ q2420 q2427 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2435 := Oom.fuse_cancel _ _ _ _ _ _ q2434 q2421 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2436 := Oom.fuse_both _ _ _ _ _ _ q2435 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2437 := Oom.fuse_neg _ _ _ _ _ _ q2436 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2433
   have q2438 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2421 q2403))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2421 (Oom.dot
     (Int.ofNat 1) q2427 Oom.dotZ)))) _ q2425 (@Oom.FM.Forward.trivialImp _) q2437
   have q2439 := Oom.fuse_cancel _ _ _ _ _ _ q2430 q2421 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2440 := Oom.fuse_both _ _ _ _ _ _ q2439 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2441 := Oom.fuse_pos _ _ _ _ _ _ q2440 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2438)
   have q2442 := Oom.fuse_neg _ _ _ _ _ _ q2424 rfl rfl rfl false false q2441
   have q2443 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2402 (Oom.dot (Int.ofNat 1) q2421 Oom.dotZ)))) _ _ (And.right q2419) q2442 (@Oom.FM.Forward.constImp _ _ q2270)
   let q2445 := Oom.L q17
   let q2446 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2445 (Oom.dot (Int.ofNat 1) q541 (Oom.dot (Int.ofNat 104) q154 (Oom.dot (Int.ofNat 50000) q99 q22))))
   have q2454 := Oom.fuse_both _ _ _ _ _ _ q949 q99 (Int.negSucc 99999) (Int.ofNat 50000) (Int.negSucc 49999) rfl
   have q2455 := Oom.fuse_cancel _ _ _ _ _ _ q2454 q154 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q2456 := Oom.fuse_cancel _ _ _ _ _ _ q2455 q541 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2457 := Oom.fuse_left _ _ _ _ _ _ q2456 q717 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2458 := Oom.fuse_cancel _ _ _ _ _ _ q2457 q2445 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2459 := Oom.fuse_both _ _ _ _ _ _ q2458 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q2462 := fun (q2444 : Oom.Miss false q2446 → False) (q2447 : Oom.Miss true q546 → Oom.Miss true q2406 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q2445 q721)) → False) (q2448 : Oom.Miss true q546)
     (q2449 : Oom.Miss true q2406) (q2450 : Oom.Miss true q720) => have q2452 := (fun (q2451 : Oom.Miss false q2446) => q2444 q2451 :); have q2461 := (fun (q2453 : Oom.Holds false q2446) =>
     have q2460 := (Oom.fuse_pos _ _ _ _ _ _ q2459 rfl rfl rfl true _ q2450 q2453 :); (q2447 q2448 q2449 q2460 :) :); (Oom.pivot _ _ q2452 q2461 :)
   let q2464 := Oom.L q16
   let q2465 := Oom.L (Focus.hop f)
   have q2468 := fun (q2463 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2445 (Oom.dot (Int.ofNat 1) q2464 (Oom.dot (Int.ofNat 1) q2465 Oom.dotZ))))) (q2466 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q2445 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q17)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2445 _ _ _ (@Oom.Order.step _ _ q2465 q2464 _ _ rfl) rfl) q2463) q2466
   have q2469 := Oom.fuse_right _ _ _ _ _ _ q988 q99 (Int.ofNat 50000) (Int.negSucc 49999) rfl
   have q2470 := Oom.fuse_right _ _ _ _ _ _ q2469 q154 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q2471 := Oom.fuse_right _ _ _ _ _ _ q2470 q541 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2472 := Oom.fuse_left _ _ _ _ _ _ q2471 q2465 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2473 := Oom.fuse_left _ _ _ _ _ _ q2472 q2464 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2474 := Oom.fuse_cancel _ _ _ _ _ _ q2473 q2445 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2475 := Oom.fuse_both _ _ _ _ _ _ q2474 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2476 := Oom.fuse_cancel _ _ _ _ _ _ q560 q99 (Int.negSucc 49999) (Int.ofNat 50000) rfl
   have q2477 := Oom.fuse_left _ _ _ _ _ _ q2476 q154 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q2478 := Oom.fuse_left _ _ _ _ _ _ q2477 q541 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2479 := Oom.fuse_left _ _ _ _ _ _ q2478 q2465 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2480 := Oom.fuse_cancel _ _ _ _ _ _ q2479 q2464 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2481 := Oom.fuse_both _ _ _ _ _ _ q2480 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2482 := Oom.fuse_cancel _ _ _ _ _ _ q949 q154 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q2483 := Oom.fuse_cancel _ _ _ _ _ _ q2482 q541 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2484 := Oom.fuse_cancel _ _ _ _ _ _ q2483 q2465 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2485 := Oom.fuse_both _ _ _ _ _ _ q2484 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2486 := Oom.eq_le (Focus.hop f) _ (@Eq.refl ℕ (f.b * f.w))
   have q2487 := Oom.fuse_right _ _ _ _ _ _ q988 q154 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q2488 := Oom.fuse_right _ _ _ _ _ _ q2487 q541 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q2489 := Oom.L (f.b * f.w)
   have q2490 := Oom.fuse_left _ _ _ _ _ _ q2488 q2489 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2491 := Oom.fuse_cancel _ _ _ _ _ _ q2490 q2465 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2492 := Oom.fuse_both _ _ _ _ _ _ q2491 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q2495 := Oom.dot (Int.negSucc 0) q2489 Oom.dotZ
   have q2496 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (f.b * f.w))
   have q2498 := fun (q2493 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2489 (Oom.dot (Int.ofNat 1) q1200 (Oom.dot (Int.ofNat 1) q989 Oom.dotZ))))) (q2494 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU q2495)) => And.left q2496 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2489 _ _ _ (@Oom.Order.step _ _ q989 q1200 _ _ rfl) rfl) q2493) q2494
   have q2499 := Oom.fuse_left _ _ _ _ _ _ q2487 q989 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2500 := Oom.fuse_right _ _ _ _ _ _ q2499 q541 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2501 := Oom.fuse_left _ _ _ _ _ _ q2500 q1200 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2502 := Oom.fuse_cancel _ _ _ _ _ _ q2501 q2489 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2503 := Oom.fuse_both _ _ _ _ _ _ q2502 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2504 := Oom.fuse_cancel _ _ _ _ _ _ q560 q154 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q2505 := Oom.fuse_left _ _ _ _ _ _ q2504 q989 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2506 := Oom.fuse_cancel _ _ _ _ _ _ q2505 q541 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2507 := Oom.fuse_cancel _ _ _ _ _ _ q2506 q1200 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2508 := Oom.fuse_both _ _ _ _ _ _ q2507 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2509 := Oom.fuse_pos _ _ _ _ _ _ q2508 rfl rfl rfl true _ q1014 (Oom.FM.Forward.toHolds _ _ q1304)
   have q2510 := Oom.fuse_neg _ _ _ _ _ _ q2503 rfl rfl rfl false false q2509
   have q2511 := Oom.fuse_left _ _ _ _ _ _ q1261 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2512 := Oom.fuse_right _ _ _ _ _ _ q2511 q99 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999) rfl
   have q2513 := Oom.fuse_cancel _ _ _ _ _ _ q2512 q154 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q2514 := Oom.fuse_both _ _ _ _ _ _ q2513 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2515 := Oom.fuse_left _ _ _ _ _ _ q1265 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2516 := Oom.fuse_right _ _ _ _ _ _ q2515 q68 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
   have q2517 := Oom.fuse_cancel _ _ _ _ _ _ q2516 q99 (Int.negSucc 103999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2518 := Oom.fuse_both _ _ _ _ _ _ q2517 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2519 := Oom.fuse_left _ _ _ _ _ _ q1269 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2520 := Oom.fuse_right _ _ _ _ _ _ q2519 q37 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) q1270
   have q2521 := Oom.fuse_cancel _ _ _ _ _ _ q2520 q68 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2522 := Oom.fuse_both _ _ _ _ _ _ q2521 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2523 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q2524 := Oom.fuse_left _ _ _ _ _ _ q2523 q21 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2525 := Oom.fuse_cancel _ _ _ _ _ _ q2524 q37 (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2526 := Oom.fuse_both _ _ _ _ _ _ q2525 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q1276
   have q2527 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q2528 := Oom.fuse_cancel _ _ _ _ _ _ q2527 q21 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2529 := Oom.fuse_both _ _ _ _ _ _ q2528 Oom.dotU (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 0) (Int.negSucc 0) q1276
   have q2530 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor q20)
   have q2531 := Oom.fuse_pos _ _ _ _ _ _ q2529 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2530
   have q2532 := Oom.fuse_pos _ _ _ _ _ _ q2526 rfl rfl rfl true _ q2531 q869
   have q2533 := Oom.fuse_pos _ _ _ _ _ _ q2522 rfl rfl rfl true _ q2532 q820
   have q2534 := Oom.fuse_pos _ _ _ _ _ _ q2518 rfl rfl rfl true _ q2533 q1280
   have q2535 := Oom.fuse_pos _ _ _ _ _ _ q2514 rfl rfl rfl true _ q2534 q1282
   have q2536 := Oom.fuse_left _ _ _ _ _ _ q560 q154 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q2537 := Oom.fuse_cancel _ _ _ _ _ _ q2536 q541 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2538 := Oom.fuse_both _ _ _ _ _ _ q2537 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2539 := Oom.fuse_pos _ _ _ _ _ _ q2538 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2535 q1294
   have q2540 := Oom.fuse_cancel _ _ _ _ _ _ q2488 q2489 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2541 := Oom.fuse_both _ _ _ _ _ _ q2540 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2542 := Oom.fuse_neg _ _ _ _ _ _ q2541 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2539
   have q2543 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2498 q2510 q2542)
   have q2544 := Oom.fuse_cancel _ _ _ _ _ _ q2483 q2489 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2545 := Oom.fuse_both _ _ _ _ _ _ q2544 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2546 := Oom.fuse_pos _ _ _ _ _ _ q2545 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2543
   have q2547 := Oom.fuse_neg _ _ _ _ _ _ q2492 rfl rfl rfl false false q2546
   have q2548 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2465 (Oom.dot (Int.ofNat 1) q2489 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2486) q2547
   have q2549 := Oom.fuse_pos _ _ _ _ _ _ q2485 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2548)
   have q2550 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q16) _ (shield_eq 50000) (@Eq.refl Bool true)
   have q2551 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 50000)
   have q2552 := Oom.fuse_right _ _ _ _ _ _ q2551 q99 (Int.ofNat 50000) (Int.negSucc 0) rfl
   have q2553 := Oom.fuse_left _ _ _ _ _ _ q2552 q1529 (Int.ofNat 50000) (Int.ofNat 1) rfl
   have q2554 := Oom.fuse_cancel _ _ _ _ _ _ q2553 q2464 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2555 := Oom.fuse_both _ _ _ _ _ _ q2554 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2556 := Oom.fuse_neg _ _ _ _ _ _ q2555 rfl rfl rfl false false q1551
   have q2557 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000000000) (Int.ofNat 1)
   have q2558 := Oom.fuse_right _ _ _ _ _ _ q2557 q37 (Int.negSucc 999999999999999999) (Int.negSucc 49999999999999999999999999999999999999999999999999999999999) rfl
   have q2559 := Oom.fuse_cancel _ _ _ _ _ _ q2558 q68 (Int.negSucc 49999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2560 := Oom.fuse_both _ _ _ _ _ _ q2559 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2561 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000000000000000000000000000) (Int.ofNat 50000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q2562 := Oom.fuse_cancel _ _ _ _ _ _ q2561 q37 (Int.negSucc 49999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2563 := @Eq.refl ℤ (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q2564 := Oom.fuse_both _ _ _ _ _ _ q2562 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2563
   have q2565 := Oom.fuse_pos _ _ _ _ _ _ q2564 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q869
   have q2566 := Oom.fuse_pos _ _ _ _ _ _ q2560 rfl rfl rfl true _ q2565 q820
   have q2567 := Oom.fuse_right _ _ _ _ _ _ q481 q68 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 49999999999999999999999999999999999999999) rfl
   have q2568 := Oom.fuse_cancel _ _ _ _ _ _ q2567 q99 (Int.negSucc 49999) (Int.ofNat 1) rfl
   have q2569 := Oom.fuse_both _ _ _ _ _ _ q2568 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2570 := Oom.fuse_pos _ _ _ _ _ _ q2569 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2566 q1280
   have q2571 := Oom.fuse_right _ _ _ _ _ _ q56 q99 (Int.ofNat 50000) (Int.negSucc 49999) rfl
   have q2572 := Oom.fuse_cancel _ _ _ _ _ _ q2571 q2464 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2573 := Oom.fuse_both _ _ _ _ _ _ q2572 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2574 := Oom.fuse_neg _ _ _ _ _ _ q2573 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2570
   have q2575 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2464 (Oom.dot (Int.ofNat 50000) q1529 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2464 Oom.dotZ))) _ q2550 q2556 q2574
   have q2576 := Oom.fuse_pos _ _ _ _ _ _ q2481 rfl rfl rfl true _ q2549 (Oom.FM.Forward.toHolds _ _ q2575)
   have q2577 := Oom.fuse_neg _ _ _ _ _ _ q2475 rfl rfl rfl false false q2576
   have q2578 := Oom.fuse_left _ _ _ _ _ _ q560 q99 (Int.negSucc 49999) (Int.negSucc 49999) rfl
   have q2579 := Oom.fuse_left _ _ _ _ _ _ q2578 q154 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q2580 := Oom.fuse_cancel _ _ _ _ _ _ q2579 q541 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2581 := Oom.fuse_both _ _ _ _ _ _ q2580 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2582 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000050000) (Int.ofNat 1)
   have q2583 := Oom.fuse_left _ _ _ _ _ _ q2582 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2584 := Oom.fuse_right _ _ _ _ _ _ q2583 q68 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 104000000000000049999999999999999999999999999999999999999) rfl
   have q2585 := Oom.fuse_cancel _ _ _ _ _ _ q2584 q99 (Int.negSucc 104000000000000049999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2586 := Oom.fuse_both _ _ _ _ _ _ q2585 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2587 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000050000000000000000000000000000000000000000) (Int.ofNat 1)
   have q2588 := Oom.fuse_left _ _ _ _ _ _ q2587 q21 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2589 := @Eq.refl ℤ (Int.negSucc 104000000000000049999999999999999999999999999999999999999999999999999999999)
   have q2590 := Oom.fuse_right _ _ _ _ _ _ q2588 q37 (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000049999999999999999999999999999999999999999999999999999999999) q2589
   have q2591 := Oom.fuse_cancel _ _ _ _ _ _ q2590 q68 (Int.negSucc 104000000000000049999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2592 := Oom.fuse_both _ _ _ _ _ _ q2591 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2593 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000050000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q2594 := Oom.fuse_left _ _ _ _ _ _ q2593 q21 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2595 := Oom.fuse_cancel _ _ _ _ _ _ q2594 q37 (Int.negSucc 104000000000000049999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2596 := @Eq.refl ℤ (Int.negSucc 104000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q2597 := Oom.fuse_both _ _ _ _ _ _ q2595 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000) q2596
   have q2598 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000050000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q2599 := Oom.fuse_cancel _ _ _ _ _ _ q2598 q21 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2600 := Oom.fuse_both _ _ _ _ _ _ q2599 Oom.dotU (Int.negSucc 104000000000000050000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 0) (Int.negSucc 0) q2596
   have q2601 := Oom.fuse_pos _ _ _ _ _ _ q2600 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2530
   have q2602 := Oom.fuse_pos _ _ _ _ _ _ q2597 rfl rfl rfl true _ q2601 q869
   have q2603 := Oom.fuse_pos _ _ _ _ _ _ q2592 rfl rfl rfl true _ q2602 q820
   have q2604 := Oom.fuse_pos _ _ _ _ _ _ q2586 rfl rfl rfl true _ q2603 q1280
   have q2605 := Oom.fuse_both _ _ _ _ _ _ q2511 q99 (Int.negSucc 49999) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000049999) rfl
   have q2606 := Oom.fuse_cancel _ _ _ _ _ _ q2605 q154 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q2607 := Oom.fuse_both _ _ _ _ _ _ q2606 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2608 := Oom.fuse_pos _ _ _ _ _ _ q2607 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2604 q1282
   have q2609 := Oom.fuse_pos _ _ _ _ _ _ q2581 rfl rfl rfl true _ q2608 q1294
   have q2610 := Oom.fuse_cancel _ _ _ _ _ _ q2471 q2445 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2611 := Oom.fuse_both _ _ _ _ _ _ q2610 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2612 := Oom.fuse_neg _ _ _ _ _ _ q2611 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2609
   let q2614 := Oom.L (q2401 + q17)
   let q2615 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2614 q721)
   have q2623 := Oom.fuse_left _ _ _ _ _ _ q1789 q2402 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2624 := Oom.fuse_cancel _ _ _ _ _ _ q2623 q2614 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2625 := Oom.fuse_both _ _ _ _ _ _ q2624 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2627 := Oom.fuse_left _ _ _ _ _ _ q1789 q2445 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2628 := Oom.fuse_cancel _ _ _ _ _ _ q2627 q2614 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2629 := Oom.fuse_both _ _ _ _ _ _ q2628 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2632 := fun (q2613 : Oom.Miss true q2615 → Oom.Miss true q546 → False) (q2616 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2614 (Oom.dot (Int.ofNat 1) q2402 Oom.dotZ))) → Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2614 (Oom.dot (Int.ofNat 1) q2445 Oom.dotZ))) → False) (q2617 : Oom.Miss true q546) (q2618 : Oom.Miss true q2406) (q2619 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.ofNat 1) q2445 q721))) => have q2621 := (fun (q2620 : Oom.Miss true q2615) => q2613 q2620 q2617 :); have q2631 := (fun (q2622 : Oom.Holds true q2615) => have q2626 := (Oom.fuse_pos _ _ _ _ _ _ q2625 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2618 q2622 :); have q2630 := (Oom.fuse_pos _ _ _ _ _ _ q2629 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2619 q2622 :); (q2616 q2626 q2630 :) :);
     (Oom.pivot _ _ q2621 q2631 :)
   let q2634 := peak fun (i : Bool × (Unit ⊕ Fin q4)) => OfNat.ofNat (nat_lit 0) + ((tally fun (i_1 : Fin f.b) => (tally fun (i_2 : (Fin q10 × q9.Site) × Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => i_2.2.val) (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => ((s.2.1 (Base.shift q8 i.1 i_2.1.1 false) i_1).width (Base.link q8 i.1 i_2.1)).val)) + q15) + ((tally fun (i_1 : Fin f.b) => (tally fun
     (i_2 : (Fin q10 × q9.Site) × Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin
     (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => i_2.2.val) (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin
     (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => ((s.2.1 (Base.shift q8 i.1 i_2.1.1 true) i_1).width
     (Base.link q8 i.1 i_2.1)).val)) + q15) + OfNat.ofNat (nat_lit 0))) + q17
   let q2635 := Oom.L q2634
   let q2636 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2635 (Oom.dot (Int.ofNat 1) q2614 Oom.dotZ))
   have q2643 := Oom.fuse_right _ _ _ _ _ _ q1433 q2614 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2644 := Oom.fuse_cancel _ _ _ _ _ _ q2643 q2635 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2645 := Oom.fuse_both _ _ _ _ _ _ q2644 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2648 := fun (q2633 : Oom.Miss false q2636 → False) (q2637 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2635 q721)) → Oom.Miss true q546 → False) (q2638 : Oom.Miss true q2615)
     (q2639 : Oom.Miss true q546) => have q2641 := (fun (q2640 : Oom.Miss false q2636) => q2633 q2640 :); have q2647 := (fun (q2642 : Oom.Holds false q2636) => have q2646 := (Oom.fuse_pos _ _ _ _ _ _ q2645 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2638 q2642 :); (q2637 q2646 q2639 :) :); (Oom.pivot _ _ q2641 q2647 :)
   have q2709 := fun (q2649 : Bool × (Unit ⊕ Fin q4)) => have q2673 := (fun (q2650 : Fin f.b) => have q2667 := (fun (q2651 : (Fin q10 × q9.Site) × Fin (spool f)) => have q2653 := (Nat.le_trans (Nat.le_of_lt (@Oom.fin_lt (spool f) q2651.2))
     (Nat.le_refl (spool f)) :); have q2654 := (fun (q2652 : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + 1) → Fin f.b → Key ((Fin (q10 + 1) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin
     (q10 + 1) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => q2653 :); have q2655 := (Oom.Push.add _ _ _ _ (peak_le q2654)
     (Nat.le_refl 1) :); have q2656 := (@Eq.refl ℕ (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => q2651.2.val) + OfNat.ofNat (nat_lit 1))) :); have q2657 := (Oom.eq_le (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key
     ((Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => q2651.2.val) _ q2656 :); have q2661 := (fun
     (q2658 : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + 1) → Fin f.b → Key ((Fin (q10 + 1) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin
     (q10 + 1) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => have q2659 := (@Oom.fin_lt q14 ((q2658.2.1
     (Base.shift q8 q2649.1 q2651.1.1 false) q2650).width (Base.link q8 q2649.1 q2651.1)) :); (Nat.le_trans (Nat.le_of_lt q2659) (Nat.le_refl q14) :) :); have q2662 := (Oom.Push.add _ _ _ _ (peak_le q2661) (Nat.le_refl 1) :);
     have q2663 := (@Eq.refl ℕ (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => ((s.2.1 (Base.shift q8 q2649.1 q2651.1.1 false) q2650).width (Base.link q8 q2649.1 q2651.1)).val) + OfNat.ofNat (nat_lit 1))) :); have q2664 := (Oom.eq_le (span fun
     (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin
     (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => ((s.2.1
     (Base.shift q8 q2649.1 q2651.1.1 false) q2650).width (Base.link q8 q2649.1 q2651.1)).val) _ q2663 :); have q2665 := (Oom.Push.maxi _ _ _ _ (Nat.le_trans q2657 (Oom.Push.cLog _ _ q2655)) (Nat.le_trans q2664
     (Oom.Push.cLog _ _ q2662)) :); (Oom.Push.add _ _ _ _ (Nat.le_refl (0 + (0 + 0 + 0))) (Oom.Push.mul _ _ _ _ (Nat.le_refl 16) q2665) :) :); have q2668 := (Oom.Push.mul _ _ _ _ (Nat.le_refl q1018) (peak_le q2667) :);
     have q2669 := (@Oom.sum_bound ((Fin q10 × q9.Site) × Fin (spool f)) (Fintype.ofFinite ((Fin q10 × q9.Site) × Fin (spool f))) (fun (i : (Fin q10 × q9.Site) × Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => i.2.val) (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => ((s.2.1 (Base.shift q8 q2649.1 i.1.1 false) q2650).width (Base.link q8 q2649.1 i.1)).val)) :); have q2670 := (@Eq.refl ℕ (@Finset.sum ((Fin q10 × q9.Site) × Fin
     (spool f)) ℕ _ (@Finset.univ ((Fin q10 × q9.Site) × Fin (spool f)) (Fintype.ofFinite ((Fin q10 × q9.Site) × Fin (spool f)))) (fun (i : (Fin q10 × q9.Site) × Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => i.2.val) (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => ((s.2.1 (Base.shift q8 q2649.1 i.1.1 false) q2650).width (Base.link q8 q2649.1 i.1)).val))) :); have q2671 := (Oom.eq_le (tally fun (i : (Fin q10 × q9.Site) × Fin
     (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat
     (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => i.2.val) (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin
     (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => ((s.2.1 (Base.shift q8 q2649.1 i.1.1 false) q2650).width
     (Base.link q8 q2649.1 i.1)).val)) _ q2670 :); (Oom.Push.add _ _ _ _ (Nat.le_trans q2671 (Nat.le_trans q2669 q2668)) (Nat.le_refl q15) :) :); have q2674 := (Oom.Push.mul _ _ _ _ (Nat.le_refl (Nat.card (Fin f.b))) (peak_le q2673) :);
     have q2675 := (@Oom.sum_bound (Fin f.b) (Fintype.ofFinite (Fin f.b)) (fun (i : Fin f.b) => (tally fun (i_1 : (Fin q10 × q9.Site) × Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => i_1.2.val) (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => ((s.2.1 (Base.shift q8 q2649.1 i_1.1.1 false) i).width (Base.link q8 q2649.1 i_1.1)).val)) + q15) :); have q2676 := (@Eq.refl ℕ (@Finset.sum (Fin f.b) ℕ _
     (@Finset.univ (Fin f.b) (Fintype.ofFinite (Fin f.b))) (fun (i : Fin f.b) => (tally fun (i_1 : (Fin q10 × q9.Site) × Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => i_1.2.val) (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => ((s.2.1 (Base.shift q8 q2649.1 i_1.1.1 false) i).width (Base.link q8 q2649.1 i_1.1)).val)) + q15)) :); have q2677 := (Oom.eq_le (tally fun (i : Fin f.b) => (tally fun
     (i_1 : (Fin q10 × q9.Site) × Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin
     (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => i_1.2.val) (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin
     (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => ((s.2.1 (Base.shift q8 q2649.1 i_1.1.1 false) i).width
     (Base.link q8 q2649.1 i_1.1)).val)) + q15) _ q2676 :); have q2701 := (fun (q2678 : Fin f.b) => have q2695 := (fun (q2679 : (Fin q10 × q9.Site) × Fin (spool f)) => have q2681 := (Nat.le_trans (Nat.le_of_lt (@Oom.fin_lt
     (spool f) q2679.2)) (Nat.le_refl (spool f)) :); have q2682 := (fun (q2680 : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + 1) → Fin f.b → Key ((Fin (q10 + 1) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k)
     (spool f) b) × (Fin f.b → (Fin (q10 + 1) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => q2681 :); have q2683 := (Oom.Push.add _ _ _ _
     (peak_le q2682) (Nat.le_refl 1) :); have q2684 := (@Eq.refl ℕ (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => q2679.2.val) + OfNat.ofNat (nat_lit 1))) :); have q2685 := (Oom.eq_le (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key
     ((Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => q2679.2.val) _ q2684 :); have q2689 := (fun
     (q2686 : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + 1) → Fin f.b → Key ((Fin (q10 + 1) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin
     (q10 + 1) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => have q2687 := (@Oom.fin_lt q14 ((q2686.2.1
     (Base.shift q8 q2649.1 q2679.1.1 true) q2678).width (Base.link q8 q2649.1 q2679.1)) :); (Nat.le_trans (Nat.le_of_lt q2687) (Nat.le_refl q14) :) :); have q2690 := (Oom.Push.add _ _ _ _ (peak_le q2689) (Nat.le_refl 1) :);
     have q2691 := (@Eq.refl ℕ (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => ((s.2.1 (Base.shift q8 q2649.1 q2679.1.1 true) q2678).width (Base.link q8 q2649.1 q2679.1)).val) + OfNat.ofNat (nat_lit 1))) :); have q2692 := (Oom.eq_le (span fun
     (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin
     (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => ((s.2.1
     (Base.shift q8 q2649.1 q2679.1.1 true) q2678).width (Base.link q8 q2649.1 q2679.1)).val) _ q2691 :); have q2693 := (Oom.Push.maxi _ _ _ _ (Nat.le_trans q2685 (Oom.Push.cLog _ _ q2683)) (Nat.le_trans q2692 (Oom.Push.cLog _ _ q2690)) :);
     (Oom.Push.add _ _ _ _ (Nat.le_refl (0 + (0 + 0 + 0))) (Oom.Push.mul _ _ _ _ (Nat.le_refl 16) q2693) :) :); have q2696 := (Oom.Push.mul _ _ _ _ (Nat.le_refl q1018) (peak_le q2695) :); have q2697 := (@Oom.sum_bound
     ((Fin q10 × q9.Site) × Fin (spool f)) (Fintype.ofFinite ((Fin q10 × q9.Site) × Fin (spool f))) (fun (i : (Fin q10 × q9.Site) × Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => i.2.val) (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => ((s.2.1 (Base.shift q8 q2649.1 i.1.1 true) q2678).width (Base.link q8 q2649.1 i.1)).val)) :); have q2698 := (@Eq.refl ℕ (@Finset.sum ((Fin q10 × q9.Site) × Fin
     (spool f)) ℕ _ (@Finset.univ ((Fin q10 × q9.Site) × Fin (spool f)) (Fintype.ofFinite ((Fin q10 × q9.Site) × Fin (spool f)))) (fun (i : (Fin q10 × q9.Site) × Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => i.2.val) (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => ((s.2.1 (Base.shift q8 q2649.1 i.1.1 true) q2678).width (Base.link q8 q2649.1 i.1)).val))) :); have q2699 := (Oom.eq_le (tally fun (i : (Fin q10 × q9.Site) × Fin
     (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat
     (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => i.2.val) (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin
     (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => ((s.2.1 (Base.shift q8 q2649.1 i.1.1 true) q2678).width
     (Base.link q8 q2649.1 i.1)).val)) _ q2698 :); (Oom.Push.add _ _ _ _ (Nat.le_trans q2699 (Nat.le_trans q2697 q2696)) (Nat.le_refl q15) :) :); have q2702 := (Oom.Push.mul _ _ _ _ (Nat.le_refl (Nat.card (Fin f.b))) (peak_le q2701) :);
     have q2703 := (@Oom.sum_bound (Fin f.b) (Fintype.ofFinite (Fin f.b)) (fun (i : Fin f.b) => (tally fun (i_1 : (Fin q10 × q9.Site) × Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => i_1.2.val) (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => ((s.2.1 (Base.shift q8 q2649.1 i_1.1.1 true) i).width (Base.link q8 q2649.1 i_1.1)).val)) + q15) :); have q2704 := (@Eq.refl ℕ (@Finset.sum (Fin f.b) ℕ _
     (@Finset.univ (Fin f.b) (Fintype.ofFinite (Fin f.b))) (fun (i : Fin f.b) => (tally fun (i_1 : (Fin q10 × q9.Site) × Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => i_1.2.val) (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => ((s.2.1 (Base.shift q8 q2649.1 i_1.1.1 true) i).width (Base.link q8 q2649.1 i_1.1)).val)) + q15)) :); have q2705 := (Oom.eq_le (tally fun (i : Fin f.b) => (tally fun
     (i_1 : (Fin q10 × q9.Site) × Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin
     (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => i_1.2.val) (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin
     (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => ((s.2.1 (Base.shift q8 q2649.1 i_1.1.1 true) i).width
     (Base.link q8 q2649.1 i_1.1)).val)) + q15) _ q2704 :); have q2706 := (Oom.Push.add _ _ _ _ (Nat.le_trans q2705 (Nat.le_trans q2703 q2702)) (Nat.le_refl 0) :); have q2707 := (Oom.Push.add _ _ _ _ (Nat.le_trans q2677
     (Nat.le_trans q2675 q2674)) q2706 :); (Oom.Push.add _ _ _ _ (Oom.Push.add _ _ _ _ (Nat.le_refl 0) q2707) (Nat.le_refl q17) :)
   let q2711 := Oom.L (Nat.card (Bool × (Unit ⊕ Fin q4)) * q2634)
   let q2712 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2711 q545)
   have q2718 := Oom.fuse_left _ _ _ _ _ _ q1788 q717 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2719 := Oom.fuse_left _ _ _ _ _ _ q2718 q2635 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2720 := Oom.fuse_cancel _ _ _ _ _ _ q2719 q2711 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2721 := Oom.fuse_both _ _ _ _ _ _ q2720 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2726 := fun (q2710 : Oom.Miss true q2712 → False) (q2713 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2711 (Oom.dot (Int.ofNat 1) q2635 (Oom.dot (Int.ofNat 1) q717 Oom.dotZ)))) → Oom.Miss false
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2711 Oom.dotZ)) → False) (q2714 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2635 q721))) (q2715 : Oom.Miss true q546) => have q2724 := (fun
     (q2717 : Oom.Holds true q2712) => have q2722 := (Oom.fuse_pos _ _ _ _ _ _ q2721 rfl rfl rfl false _ q2714 q2717 :); (q2713 q2722 (@Oom.fuse_pos _ _ _ _ q2712 q546 (@Oom.fuse_both _ _ _ _ _ q545
     (@Oom.fuse_cancel _ _ _ _ q545 q545 q1788 q2711 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2715 q2717) :) :);
     (Oom.pivot _ _ (fun (q2716 : Oom.Miss true q2712) => q2710 q2716) q2724 :)
   let q2728 := Oom.L q18
   let q2729 := Oom.dot (Int.ofNat 1) q2711 Oom.dotZ
   let q2730 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2728 q2729)
   have q2736 := Oom.fuse_right _ _ _ _ _ _ q1425 q2711 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2737 := Oom.fuse_cancel _ _ _ _ _ _ q2736 q2728 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2738 := Oom.fuse_both _ _ _ _ _ _ q2737 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2741 := fun (q2727 : Oom.Miss false q2730 → False) (q2731 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2728 q545)) → False) (q2732 : Oom.Miss true q2712) => have q2734 := (fun
     (q2733 : Oom.Miss false q2730) => q2727 q2733 :); have q2740 := (fun (q2735 : Oom.Holds false q2730) => have q2739 := (Oom.fuse_pos _ _ _ _ _ _ q2738 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2732 q2735 :);
     (q2731 q2739 :) :); (Oom.pivot _ _ q2734 q2740 :)
   have q2742 := Oom.fuse_right _ _ _ _ _ _ q56 q2711 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q2743 := @Oom.L (@Finset.sum (Bool × (Unit ⊕ Fin q4)) ℕ _ (@Finset.univ (Bool × (Unit ⊕ Fin q4)) (Fintype.ofFinite (Bool × (Unit ⊕ Fin q4)))) (fun (i : Bool × (Unit ⊕ Fin q4)) => OfNat.ofNat (nat_lit 0) + ((tally fun
     (i_1 : Fin f.b) => (tally fun (i_2 : (Fin q10 × q9.Site) × Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun
     (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin
     (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => i_2.2.val) (span fun
     (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin
     (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => ((s.2.1 (Base.shift q8 i.1 i_2.1.1 false) i_1).width
     (Base.link q8 i.1 i_2.1)).val)) + q15) + ((tally fun (i_1 : Fin f.b) => (tally fun (i_2 : (Fin q10 × q9.Site) × Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => i_2.2.val) (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => ((s.2.1 (Base.shift q8 i.1 i_2.1.1 true) i_1).width (Base.link q8 i.1 i_2.1)).val)) + q15) + OfNat.ofNat (nat_lit 0))) + q17))
   have q2744 := Oom.fuse_left _ _ _ _ _ _ q2742 q2743 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2745 := Oom.fuse_cancel _ _ _ _ _ _ q2744 q2728 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2746 := Oom.fuse_both _ _ _ _ _ _ q2745 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2747 := Oom.fuse_cancel _ _ _ _ _ _ q62 q2711 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2748 := Oom.fuse_cancel _ _ _ _ _ _ q2747 q2743 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2749 := Oom.fuse_both _ _ _ _ _ _ q2748 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2750 := @Oom.sum_bound (Bool × (Unit ⊕ Fin q4)) (Fintype.ofFinite (Bool × (Unit ⊕ Fin q4))) (fun (i : Bool × (Unit ⊕ Fin q4)) => OfNat.ofNat (nat_lit 0) + ((tally fun (i_1 : Fin f.b) => (tally fun (i_2 : (Fin q10 × q9.Site) × Fin
     (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat
     (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => i_2.2.val) (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin
     (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => ((s.2.1 (Base.shift q8 i.1 i_2.1.1 false) i_1).width
     (Base.link q8 i.1 i_2.1)).val)) + q15) + ((tally fun (i_1 : Fin f.b) => (tally fun (i_2 : (Fin q10 × q9.Site) × Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0)) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => i_2.2.val) (span fun (s : (Bool → Fin f.b → Fin f.b) × (Fin (q10 + OfNat.ofNat (nat_lit 1)) → Fin f.b → Key ((Fin (q10 + OfNat.ofNat
     (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k) (spool f) b) × (Fin f.b → (Fin (q10 + OfNat.ofNat (nat_lit 1)) × q9.Site × q9.Site ⊕ Bool × Fin q10 × q9.Site) ⊕ Bool × Fin c.k → Bool → Fin
     (spool f) → Bool) × (Bool → Fin q4 × Fin f.b → Fin q4 × Fin f.b)) => ((s.2.1 (Base.shift q8 i.1 i_2.1.1 true) i_1).width (Base.link q8 i.1 i_2.1)).val)) + q15) + OfNat.ofNat (nat_lit 0))) + q17)
   have q2751 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2743 q2729)) (Oom.Laws.L_leRow _ _ q2750)
   have q2752 := Oom.fuse_pos _ _ _ _ _ _ q2749 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2751
   have q2753 := Oom.fuse_neg _ _ _ _ _ _ q2746 rfl rfl rfl false false q2752
   have q2754 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2728 (Oom.dot (Int.ofNat 1) q2743 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q18 _ (@Oom.eq_le q18 _ rfl)) q2753
   let q2756 := Oom.L q3
   have q2759 := Oom.fuse_right _ _ _ _ _ _ q56 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2760 := Oom.fuse_right _ _ _ _ _ _ q2759 q99 (Int.negSucc 99999) (Int.ofNat 100000) rfl
   have q2761 := Oom.fuse_right _ _ _ _ _ _ q2760 q154 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q2762 := Oom.fuse_right _ _ _ _ _ _ q2761 q541 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2763 := Oom.fuse_left _ _ _ _ _ _ q2762 q2756 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2764 := Oom.fuse_cancel _ _ _ _ _ _ q2763 q2728 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2765 := Oom.fuse_both _ _ _ _ _ _ q2764 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2766 := Oom.fuse_cancel _ _ _ _ _ _ q62 q21 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2767 := Oom.fuse_cancel _ _ _ _ _ _ q2766 q99 (Int.ofNat 100000) (Int.negSucc 99999) rfl
   have q2768 := Oom.fuse_cancel _ _ _ _ _ _ q2767 q154 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q2769 := Oom.fuse_cancel _ _ _ _ _ _ q2768 q541 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2770 := Oom.fuse_cancel _ _ _ _ _ _ q2769 q2756 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2771 := Oom.fuse_both _ _ _ _ _ _ q2770 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q2773 := Oom.L q2
   have q2777 := fun (q2772 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2756 (Oom.dot (Int.negSucc 0) q2773 (Oom.dot (Int.negSucc 0) q2465 Oom.dotZ))))) (q2774 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q2465 Oom.dotZ))) (q2775 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2773 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2756 _ _ _
     (@Oom.Order.step _ _ q2465 q2773 _ _ rfl) rfl) q2772) q2774 q2775
   have q2778 := Oom.fuse_left _ _ _ _ _ _ q2762 q2465 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2779 := Oom.fuse_left _ _ _ _ _ _ q2778 q2773 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2780 := Oom.fuse_cancel _ _ _ _ _ _ q2779 q2756 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2781 := Oom.fuse_both _ _ _ _ _ _ q2780 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2782 := Oom.fuse_cancel _ _ _ _ _ _ q222 q99 (Int.ofNat 100000) (Int.negSucc 99999) rfl
   have q2783 := Oom.fuse_left _ _ _ _ _ _ q2782 q154 (Int.ofNat 104) (Int.ofNat 104) rfl
   have q2784 := Oom.fuse_left _ _ _ _ _ _ q2783 q541 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2785 := Oom.fuse_left _ _ _ _ _ _ q2784 q2465 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2786 := Oom.fuse_cancel _ _ _ _ _ _ q2785 q2773 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2787 := Oom.fuse_both _ _ _ _ _ _ q2786 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2788 := Oom.fuse_cancel _ _ _ _ _ _ q2766 q154 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q2789 := Oom.fuse_cancel _ _ _ _ _ _ q2788 q541 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2790 := Oom.fuse_cancel _ _ _ _ _ _ q2789 q2465 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2791 := Oom.fuse_both _ _ _ _ _ _ q2790 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2793 := Oom.eq_le _ (Focus.hop f) (@Eq.refl ℕ (f.b * f.w))
   have q2795 := fun (q2792 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2465 q2495))) => Oom.Laws.L_leRow _ _ q2793 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q2489 q2465 _ q2495 rfl) q2792)
   have q2796 := Oom.fuse_right _ _ _ _ _ _ q2759 q154 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q2797 := Oom.fuse_right _ _ _ _ _ _ q2796 q541 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2798 := Oom.fuse_left _ _ _ _ _ _ q2797 q2489 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2799 := Oom.fuse_cancel _ _ _ _ _ _ q2798 q2465 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2800 := Oom.fuse_both _ _ _ _ _ _ q2799 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2805 := fun (q2801 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2489 (Oom.dot (Int.negSucc 0) q1200 (Oom.dot (Int.negSucc 0) q989 Oom.dotZ))))) (q2802 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q989 Oom.dotZ))) (q2803 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1200 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2489 _ _ _
     (@Oom.Order.step _ _ q989 q1200 _ _ rfl) rfl) q2801) q2802 q2803
   have q2806 := Oom.fuse_left _ _ _ _ _ _ q2796 q989 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2807 := Oom.fuse_right _ _ _ _ _ _ q2806 q541 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2808 := Oom.fuse_left _ _ _ _ _ _ q2807 q1200 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2809 := Oom.fuse_cancel _ _ _ _ _ _ q2808 q2489 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2810 := Oom.fuse_both _ _ _ _ _ _ q2809 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2811 := Oom.fuse_cancel _ _ _ _ _ _ q222 q154 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q2812 := Oom.fuse_left _ _ _ _ _ _ q2811 q989 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2813 := Oom.fuse_cancel _ _ _ _ _ _ q2812 q541 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2814 := Oom.fuse_cancel _ _ _ _ _ _ q2813 q1200 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2815 := Oom.fuse_both _ _ _ _ _ _ q2814 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2818 := fun (q2816 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q989 (Oom.dot (Int.negSucc 0) q995 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.b_eq c f)))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q995 q989 _ _ rfl) q2816)
   have q2820 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.binary c f))
   have q2822 := fun (q2819 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q291 q25))) => Oom.Laws.V_le _ _ q2820 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q21 q291 _ q25 rfl) q2819)
   have q2823 := Oom.fuse_cancel _ _ _ _ _ _ q2766 q291 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2824 := Oom.fuse_both _ _ _ _ _ _ q2823 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2825 := Oom.fuse_pos _ _ _ _ _ _ q2824 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2822)
   have q2826 := Oom.fuse_left _ _ _ _ _ _ q2759 q291 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2827 := Oom.fuse_cancel _ _ _ _ _ _ q2826 q995 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2828 := Oom.fuse_both _ _ _ _ _ _ q2827 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2829 := Oom.fuse_neg _ _ _ _ _ _ q2828 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2825
   have q2830 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q995 (Oom.dot (Int.negSucc 0) q291 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ f.d))) q2829
   have q2831 := Oom.fuse_cancel _ _ _ _ _ _ q2766 q995 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2832 := Oom.fuse_both _ _ _ _ _ _ q2831 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2833 := Oom.fuse_pos _ _ _ _ _ _ q2832 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2830)
   have q2834 := Oom.fuse_left _ _ _ _ _ _ q2759 q995 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2835 := Oom.fuse_cancel _ _ _ _ _ _ q2834 q989 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2836 := Oom.fuse_both _ _ _ _ _ _ q2835 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2837 := Oom.fuse_neg _ _ _ _ _ _ q2836 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2833
   have q2838 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2818 q2837)
   have q2839 := Oom.fuse_cancel _ _ _ _ _ _ q2766 q989 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2840 := Oom.fuse_both _ _ _ _ _ _ q2839 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2841 := Oom.fuse_pos _ _ _ _ _ _ q2840 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2838
   have q2844 := fun (q2842 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1200 q1228))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.w_eq c f))) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q1221 q1200 _ q1228 rfl) q2842)
   have q2845 := Oom.fuse_right _ _ _ _ _ _ q56 q154 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q2846 := Oom.fuse_right _ _ _ _ _ _ q2845 q541 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2847 := Oom.fuse_left _ _ _ _ _ _ q2846 q1221 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2848 := Oom.fuse_cancel _ _ _ _ _ _ q2847 q1200 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2849 := Oom.fuse_both _ _ _ _ _ _ q2848 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2850 := Oom.fuse_cancel _ _ _ _ _ _ q62 q154 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q2851 := Oom.fuse_cancel _ _ _ _ _ _ q2850 q541 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2852 := Oom.fuse_cancel _ _ _ _ _ _ q2851 q1221 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2853 := Oom.fuse_both _ _ _ _ _ _ q2852 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2858 := fun (q2854 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1221 (Oom.dot (Int.negSucc 0) q1226 (Oom.dot (Int.negSucc 0) q612 Oom.dotZ))))) (q2855 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q612 Oom.dotZ))) (q2856 : Oom.Miss false q1287) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1221 _ _ _ (@Oom.Order.step _ _ q612 q1226 _ _ rfl) rfl) q2854) q2855 q2856
   have q2859 := Oom.fuse_left _ _ _ _ _ _ q2846 q612 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2860 := Oom.fuse_left _ _ _ _ _ _ q2859 q1226 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2861 := Oom.fuse_cancel _ _ _ _ _ _ q2860 q1221 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2862 := Oom.fuse_both _ _ _ _ _ _ q2861 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2863 := Oom.fuse_left _ _ _ _ _ _ q2850 q541 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2864 := Oom.fuse_left _ _ _ _ _ _ q2863 q612 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2865 := Oom.fuse_cancel _ _ _ _ _ _ q2864 q1226 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2866 := Oom.fuse_both _ _ _ _ _ _ q2865 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2869 := fun (q2867 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q612 (Oom.dot (Int.negSucc 0) q631 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q2820 (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q631 q612 _ _ rfl) q2867)
   have q2870 := Oom.fuse_right _ _ _ _ _ _ q56 q541 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2871 := Oom.fuse_left _ _ _ _ _ _ q2870 q631 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2872 := Oom.fuse_cancel _ _ _ _ _ _ q2871 q612 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2873 := Oom.fuse_both _ _ _ _ _ _ q2872 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2874 := Oom.fuse_cancel _ _ _ _ _ _ q62 q541 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2875 := Oom.fuse_cancel _ _ _ _ _ _ q2874 q631 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2876 := Oom.fuse_both _ _ _ _ _ _ q2875 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2877 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q631 (Oom.dot (Int.negSucc 0) q541 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q20))
   have q2878 := Oom.fuse_pos _ _ _ _ _ _ q2876 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2877
   have q2879 := Oom.fuse_neg _ _ _ _ _ _ q2873 rfl rfl rfl false false q2878
   have q2880 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2869 q2879)
   have q2881 := Oom.fuse_cancel _ _ _ _ _ _ q2874 q612 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2882 := Oom.fuse_both _ _ _ _ _ _ q2881 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2883 := Oom.fuse_pos _ _ _ _ _ _ q2882 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2880
   have q2884 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q1219) _ (shield_eq 104) (@Eq.refl Bool true)
   have q2885 := Oom.fuse_right _ _ _ _ _ _ q1240 q154 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q2886 := Oom.fuse_left _ _ _ _ _ _ q2885 q583 (Int.negSucc 103) (Int.negSucc 0) rfl
   have q2887 := Oom.fuse_cancel _ _ _ _ _ _ q2886 q1226 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2888 := Oom.fuse_both _ _ _ _ _ _ q2887 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2889 := Oom.fuse_neg _ _ _ _ _ _ q2888 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ q584 _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q542 _ q605 q583 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ q584 (Oom.FM.Forward.lift1 _ _ q600 q610)))
   have q2890 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1226 (Oom.dot (Int.negSucc 103) q583 Oom.dotZ)))) _ q2884 q2889
   have q2891 := Oom.fuse_pos _ _ _ _ _ _ q2866 rfl rfl rfl true _ q2883 (Oom.FM.Forward.toHolds _ _ q2890)
   have q2892 := Oom.fuse_neg _ _ _ _ _ _ q2862 rfl rfl rfl false false q2891
   have q2893 := Oom.fuse_right _ _ _ _ _ _ q62 q541 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2894 := Oom.fuse_cancel _ _ _ _ _ _ q2893 q612 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2895 := Oom.fuse_both _ _ _ _ _ _ q2894 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2896 := Oom.fuse_both _ _ _ _ _ _ q635 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2897 := Oom.fuse_pos _ _ _ _ _ _ q2896 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1294
   have q2898 := Oom.fuse_pos _ _ _ _ _ _ q2895 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2897 q2880
   let q2899 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1221 (Oom.dot (Int.negSucc 0) q541 (Oom.dot (Int.negSucc 103) q154 Oom.dotZ)))
   have q2900 := Oom.FM.Forward.constImp (Oom.Miss false q2899) _ q2898
   have q2901 := Oom.fuse_pos _ _ _ _ _ _ q1277 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q869
   have q2902 := Oom.fuse_pos _ _ _ _ _ _ q1273 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2901 q820
   have q2903 := Oom.fuse_pos _ _ _ _ _ _ q1268 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2902 q1280
   have q2904 := Oom.fuse_pos _ _ _ _ _ _ q1264 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2903 q1282
   have q2905 := Oom.fuse_right _ _ _ _ _ _ q62 q154 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q2906 := Oom.fuse_cancel _ _ _ _ _ _ q2905 q1226 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2907 := Oom.fuse_both _ _ _ _ _ _ q2906 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2908 := Oom.fuse_pos _ _ _ _ _ _ q2907 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2904 (Oom.FM.Forward.toHolds _ _ q2890)
   have q2909 := Oom.FM.Forward.constImp (Oom.Miss false q2899) _ q2908
   have q2910 := Oom.FM.Forward.lift3 _ _ _ _ q2858 q2892 q2900 q2909
   have q2911 := Oom.fuse_pos _ _ _ _ _ _ q2853 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2910)
   have q2912 := Oom.fuse_neg _ _ _ _ _ _ q2849 rfl rfl rfl false false q2911
   have q2913 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2844 q2912)
   have q2914 := Oom.fuse_pos _ _ _ _ _ _ q2815 rfl rfl rfl true _ q2841 q2913
   have q2915 := Oom.fuse_neg _ _ _ _ _ _ q2810 rfl rfl rfl false false q2914
   have q2916 := Oom.fuse_cancel _ _ _ _ _ _ q1785 q989 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2917 := Oom.fuse_both _ _ _ _ _ _ q2916 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2918 := Oom.fuse_both _ _ _ _ _ _ q949 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2919 := Oom.fuse_pos _ _ _ _ _ _ q2918 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q2530
   have q2920 := Oom.fuse_pos _ _ _ _ _ _ q2917 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2919 q2838
   let q2921 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2489 (Oom.dot (Int.negSucc 0) q541 (Oom.dot (Int.negSucc 103) q154 q25)))
   have q2922 := Oom.FM.Forward.constImp (Oom.Miss false q2921) _ q2920
   have q2923 := Oom.fuse_right _ _ _ _ _ _ q2905 q541 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2924 := Oom.fuse_cancel _ _ _ _ _ _ q2923 q1200 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2925 := Oom.fuse_both _ _ _ _ _ _ q2924 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2926 := Oom.fuse_pos _ _ _ _ _ _ q1293 rfl rfl rfl false _ q2904 q1294
   have q2927 := Oom.fuse_pos _ _ _ _ _ _ q2925 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2926 q2913
   have q2928 := Oom.FM.Forward.constImp (Oom.Miss false q2921) _ q2927
   have q2929 := Oom.FM.Forward.lift3 _ _ _ _ q2805 q2915 q2922 q2928
   have q2930 := Oom.fuse_cancel _ _ _ _ _ _ q2789 q2489 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2931 := Oom.fuse_both _ _ _ _ _ _ q2930 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2932 := Oom.fuse_pos _ _ _ _ _ _ q2931 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2929)
   have q2933 := Oom.fuse_neg _ _ _ _ _ _ q2800 rfl rfl rfl false false q2932
   have q2934 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2795 q2933)
   have q2935 := Oom.fuse_pos _ _ _ _ _ _ q2791 rfl rfl rfl true _ Oom.miss_zero q2934
   have q2936 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q2) _ (shield_eq 100000) (@Eq.refl Bool true)
   have q2937 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 100000)
   have q2938 := Oom.fuse_right _ _ _ _ _ _ q2937 q99 (Int.negSucc 99999) (Int.ofNat 1) rfl
   have q2939 := Oom.fuse_left _ _ _ _ _ _ q2938 q1529 (Int.negSucc 99999) (Int.negSucc 0) rfl
   have q2940 := Oom.fuse_cancel _ _ _ _ _ _ q2939 q2773 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2941 := Oom.fuse_both _ _ _ _ _ _ q2940 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2944 := fun (q2942 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1529 (Oom.dot (Int.negSucc 0) q1539 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.S_eq c)))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1539 q1529 _ _ rfl) q2942)
   have q2945 := Oom.fuse_right _ _ _ _ _ _ q56 q99 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2946 := Oom.fuse_left _ _ _ _ _ _ q2945 q1539 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2947 := Oom.fuse_cancel _ _ _ _ _ _ q2946 q1529 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2948 := Oom.fuse_both _ _ _ _ _ _ q2947 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2949 := Oom.fuse_cancel _ _ _ _ _ _ q62 q99 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2950 := Oom.fuse_cancel _ _ _ _ _ _ q2949 q1539 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2951 := Oom.fuse_both _ _ _ _ _ _ q2950 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2952 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1539 (Oom.dot (Int.negSucc 0) q99 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dS)))
   have q2953 := Oom.fuse_pos _ _ _ _ _ _ q2951 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2952
   have q2954 := Oom.fuse_neg _ _ _ _ _ _ q2948 rfl rfl rfl false false q2953
   have q2955 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2944 q2954)
   have q2956 := Oom.fuse_cancel _ _ _ _ _ _ q2949 q1529 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2957 := Oom.fuse_both _ _ _ _ _ _ q2956 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2958 := Oom.fuse_pos _ _ _ _ _ _ q2957 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2955
   have q2959 := Oom.fuse_neg _ _ _ _ _ _ q2941 rfl rfl rfl false false q2958
   have q2960 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2773 (Oom.dot (Int.negSucc 99999) q1529 Oom.dotZ)))) _ q2936 q2959
   have q2961 := Oom.fuse_pos _ _ _ _ _ _ q2787 rfl rfl rfl true _ q2935 (Oom.FM.Forward.toHolds _ _ q2960)
   have q2962 := Oom.fuse_neg _ _ _ _ _ _ q2781 rfl rfl rfl false false q2961
   have q2963 := Oom.fuse_right _ _ _ _ _ _ q1785 q154 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q2964 := Oom.fuse_right _ _ _ _ _ _ q2963 q541 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2965 := Oom.fuse_cancel _ _ _ _ _ _ q2964 q2465 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2966 := Oom.fuse_both _ _ _ _ _ _ q2965 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2967 := Oom.fuse_pos _ _ _ _ _ _ q2529 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q2530
   have q2968 := Oom.fuse_pos _ _ _ _ _ _ q2526 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2967 q869
   have q2969 := Oom.fuse_pos _ _ _ _ _ _ q2522 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2968 q820
   have q2970 := Oom.fuse_pos _ _ _ _ _ _ q2518 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2969 q1280
   have q2971 := Oom.fuse_pos _ _ _ _ _ _ q2514 rfl rfl rfl false _ q2970 q1282
   have q2972 := Oom.fuse_pos _ _ _ _ _ _ q2538 rfl rfl rfl false _ q2971 q1294
   have q2973 := Oom.fuse_pos _ _ _ _ _ _ q2966 rfl rfl rfl false _ q2972 q2934
   let q2974 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2756 q545)
   have q2975 := Oom.FM.Forward.constImp (Oom.Miss false q2974) _ q2973
   have q2976 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100000000000000000000000000000000000000000) (Int.ofNat 1)
   have q2977 := Oom.fuse_right _ _ _ _ _ _ q2976 q37 (Int.negSucc 999999999999999999) (Int.negSucc 99999999999999999999999999999999999999999999999999999999999) rfl
   have q2978 := Oom.fuse_cancel _ _ _ _ _ _ q2977 q68 (Int.negSucc 99999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2979 := Oom.fuse_both _ _ _ _ _ _ q2978 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2980 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 100000000000000000000000000000000000000000000000000000000000) (Int.ofNat 100000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q2981 := Oom.fuse_cancel _ _ _ _ _ _ q2980 q37 (Int.negSucc 99999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2982 := @Eq.refl ℤ (Int.negSucc 100000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q2983 := Oom.fuse_both _ _ _ _ _ _ q2981 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2982
   have q2984 := Oom.fuse_pos _ _ _ _ _ _ q2983 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q869
   have q2985 := Oom.fuse_pos _ _ _ _ _ _ q2979 rfl rfl rfl false _ q2984 q820
   have q2986 := Oom.fuse_right _ _ _ _ _ _ q476 q68 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 99999999999999999999999999999999999999999) rfl
   have q2987 := Oom.fuse_cancel _ _ _ _ _ _ q2986 q99 (Int.negSucc 99999) (Int.ofNat 1) rfl
   have q2988 := Oom.fuse_both _ _ _ _ _ _ q2987 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2989 := Oom.fuse_pos _ _ _ _ _ _ q2988 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2985 q1280
   have q2990 := Oom.fuse_right _ _ _ _ _ _ q62 q99 (Int.negSucc 99999) (Int.negSucc 99999) rfl
   have q2991 := Oom.fuse_cancel _ _ _ _ _ _ q2990 q2773 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2992 := Oom.fuse_both _ _ _ _ _ _ q2991 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2993 := Oom.fuse_pos _ _ _ _ _ _ q2992 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2989 (Oom.FM.Forward.toHolds _ _ q2960)
   have q2994 := Oom.FM.Forward.constImp (Oom.Miss false q2974) _ q2993
   have q2995 := Oom.FM.Forward.lift3 _ _ _ _ q2777 q2962 q2975 q2994
   have q2996 := Oom.fuse_pos _ _ _ _ _ _ q2771 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2995)
   have q2997 := Oom.fuse_neg _ _ _ _ _ _ q2765 rfl rfl rfl true true q2996
   have q3002 := fun (q2999 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2711 (Oom.dot (Int.ofNat 1) q2635 (Oom.dot (Int.ofNat 1) q717 Oom.dotZ))))) (q3000 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q2711 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q2634 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2711 _ _ _ (@Oom.Order.step _ _ q717 q2635 _ _ rfl) rfl) q2999) q3000
   have q3009 := fun (q3006 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2380 (Oom.dot (Int.ofNat 1) q2320 (Oom.dot (Int.ofNat 1) q930 Oom.dotZ))))) (q3007 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q2380 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q2379)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2380 _ _ _ (@Oom.Order.step _ _ q930 q2320 _ _ rfl) rfl) q3006) q3007
   have q3014 := fun (q3011 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2299 (Oom.dot (Int.ofNat 1) q2248 (Oom.dot (Int.ofNat 1) q1019 Oom.dotZ))))) (q3012 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q2299 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q2298)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2299 _ _ _ (@Oom.Order.step _ _ q1019 q2248 _ _ rfl) rfl) q3011) q3012
   have q3019 := fun (q3016 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2226 (Oom.dot (Int.ofNat 1) q2204 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ))))) (q3017 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2226 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q2225)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2226 _ _ _
     (@Oom.Order.step _ _ _ q2204 _ _ rfl) rfl) q3016) q3017
   have q3023 := @And.left (Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q2160 (Oom.dot 1 q2135 Oom.dotZ))) → Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q2160 (Oom.dot 1 (Oom.L 1) Oom.dotZ))) → False) ((Oom.Miss false
     (Oom.dot 0 Oom.dotU (Oom.dot (-1) q2160 (Oom.dot 1 q2135 Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot 1 (Oom.L 1) Oom.dotZ)) → False) ∧ (Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot (-1) q2160 (Oom.dot 1
     (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot 1 q2135 Oom.dotZ)) → False)) (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q2159))
   have q3026 := @And.left (Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q2077 (Oom.dot 1 q2049 Oom.dotZ))) → Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q2077 (Oom.dot 1 (Oom.L 1) Oom.dotZ))) → False) ((Oom.Miss false
     (Oom.dot 0 Oom.dotU (Oom.dot (-1) q2077 (Oom.dot 1 q2049 Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot 1 (Oom.L 1) Oom.dotZ)) → False) ∧ (Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot (-1) q2077 (Oom.dot 1
     (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot 1 q2049 Oom.dotZ)) → False)) (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q2076))
   have q3029 := @And.left (Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q1958 (Oom.dot 1 q1804 Oom.dotZ))) → Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q1958 (Oom.dot 1 q1843 Oom.dotZ))) → False) ((Oom.Miss false
     (Oom.dot 0 Oom.dotU (Oom.dot (-1) q1958 (Oom.dot 1 q1804 Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot 1 q1843 Oom.dotZ)) → False) ∧ (Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot (-1) q1958
     (Oom.dot 1 q1843 Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot 1 q1804 Oom.dotZ)) → False)) (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1957))
   have q3031 := @And.left (Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q1768 (Oom.dot 1 q1650 Oom.dotZ))) → Oom.Miss false (Oom.dot 1 Oom.dotU (Oom.dot (-1) q1768 (Oom.dot 1 q1678 Oom.dotZ))) → False) ((Oom.Miss false
     (Oom.dot 0 Oom.dotU (Oom.dot (-1) q1768 (Oom.dot 1 q1650 Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot 1 q1678 Oom.dotZ)) → False) ∧ (Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot (-1) q1768
     (Oom.dot 1 q1678 Oom.dotZ))) → Oom.Miss false (Oom.dot 0 Oom.dotU (Oom.dot 1 q1650 Oom.dotZ)) → False)) (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1767))
   have q3037 := Oom.fuse_cancel _ _ _ _ _ _ q850 q669 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3038 := Oom.fuse_both _ _ _ _ _ _ q3037 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3039 := Oom.fuse_neg _ _ _ _ _ _ q3038 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q857
   have q3040 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q669 q859))) _ (Oom.Laws.L_leRow _ _ (Scale.R0_upper c)) q3039
   have q3041 := Oom.fuse_right _ _ _ _ _ _ q56 q37 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q3042 := Oom.L (2 ^ c.M)
   have q3043 := Oom.fuse_left _ _ _ _ _ _ q3041 q3042 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3044 := Oom.fuse_cancel _ _ _ _ _ _ q3043 q644 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3045 := Oom.fuse_both _ _ _ _ _ _ q3044 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3046 := Oom.fuse_cancel _ _ _ _ _ _ q62 q37 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3047 := Oom.fuse_cancel _ _ _ _ _ _ q3046 q3042 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3048 := Oom.fuse_both _ _ _ _ _ _ q3047 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3049 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3042 q38)) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M)))
   have q3050 := Oom.fuse_pos _ _ _ _ _ _ q3048 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3049
   have q3051 := Oom.fuse_neg _ _ _ _ _ _ q3045 rfl rfl rfl false false q3050
   have q3052 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q644 (Oom.dot (Int.ofNat 1) q3042 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Scale.M_upper c)) q3051
   have q3058 := fun (q1 : Nat.lt q3 q18) => have q2758 := (fun (q2755 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2728 (Oom.dot (Int.negSucc 0) q2756 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q2756 q2728 _ _ rfl) q2755) :); have q2998 := (Oom.combine _ _ _ q2741 q2754 (Oom.FM.Forward.lift1 _ _ q2758 q2997) :); have q3003 := (Oom.combine _ _ _ q2648 (Oom.Laws.L_leRow _ _
     (peak_le q2709)) (Oom.combine _ _ _ q2726 q2998 q3002) :); have q3004 := (Oom.combine _ _ _ q2632 q3003 (And.left (@Oom.Laws.L_add_up q2401 q17 _ rfl)) :); have q3005 := (Oom.combine _ _ _ q2462
     (Oom.FM.Forward.lift2 _ _ _ q2468 q2577 q2612) q3004 :); have q3010 := (Oom.combine _ _ _ q2397 (Oom.combine _ _ _ q2418 q2443 q3005) q3009 :); have q3015 := (Oom.combine _ _ _ q2317 (Oom.combine _ _ _ q2335 q2377 q3010) q3014 :);
     have q3020 := (Oom.combine _ _ _ q2245 (Oom.combine _ _ _ q2264 q2296 q3015) q3019 :); have q3021 := (Oom.combine _ _ _ q2223 q3020 (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q2203)) :); have q3022 := (Oom.combine _ _ _ q2201
     (Oom.Laws.L_leRow _ _ (Oom.C.add q14 1)) q3021 :); have q3024 := (Oom.combine _ _ _ q2157 (Oom.combine _ _ _ q2180 q3022 q3023) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q2134)) :); have q3025 := (Oom.combine _ _ _ q2131
     (Oom.Laws.L_leRow _ _ (Oom.C.add (spool f) 1)) q3024 :); have q3027 := (Oom.combine _ _ _ q2074 (Oom.combine _ _ _ q2107 q3025 q3026) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q2048)) :); have q3028 := (Oom.combine _ _ _ q2007 q2019
     (Oom.combine _ _ _ q2036 q2045 q3027) :); have q3030 := (Oom.combine _ _ _ q1868 q1955 (Oom.combine _ _ _ q1983 q3028 q3029) :); have q3032 := (Oom.combine _ _ _ q1802 (Oom.combine _ _ _ q1827 q1840 q3030) q3031 :);
     have q3033 := (Oom.combine _ _ _ q1674 q1675 (Oom.combine _ _ _ q1703 q1765 q3032) :); have q3034 := (Oom.combine _ _ _ q1464 q1465 (Oom.combine _ _ _ q1497 q1648 q3033) :); have q3035 := (Oom.combine _ _ _ q986 q1016
     (Oom.combine _ _ _ q1077 q1401 q3034) :); have q3036 := (Oom.combine _ _ _ q714 q715 (Oom.combine _ _ _ q776 q928 q3035) :); have q3053 := (Oom.combine _ _ _ q667 (Oom.combine _ _ _ q691 q3036 q3040) q3052 :);
     have q3054 := (Oom.combine _ _ _ q539 (Oom.FM.Forward.lift1 _ _ q173 q183) (Oom.combine _ _ _ q581 q642 q3053) :); have q3055 := (Oom.combine _ _ _ q503 (Oom.FM.Forward.lift1 _ _ q118 q152) q3054 :);
     have q3056 := (Oom.combine _ _ _ q433 (Oom.FM.Forward.lift1 _ _ q87 q97) q3055 :); have q3057 := (Oom.combine _ _ _ q369 (Oom.FM.Forward.lift1 _ _ q55 q66) q3056 :); (Oom.combine _ _ _ q35 q313 q3057 :)
   exact Nat.le_of_not_gt q3058)

variable (K : g.Keys f b) (Y : g.Rolls f)

def receipts : Receipts f :=
  fun t => g.guide f (g.returnTag f σ t) (g.anchored f σ t K Y false)

lemma pass_relay (r : Receipts f) :
    Pass (g.relay f (g.tags f σ) (g.chart f σ K) (g.paint f σ Y) r) ↔
    r = g.receipts f σ K Y ∧ ∀ t, g.Links f K Y t := by
  apply (pass_pi (fun t => g.courier f (g.returnTag f σ t)
    (g.anchored f σ t K Y false) (g.anchored f σ t K Y true) (r t))).trans
  rw [funext_iff, ← forall_and]
  refine forall_congr' fun t => ?_
  rw [pass_courier _ _ _ _ _ (g.masks_align _ _ _ _ _), shipment]
  rfl

/-- The live bits in the sending packets are exactly the traffic,
so courier overhead is two additive constants per phase. -/
lemma uses_relay (r : Receipts f) :
    f.hop * uses (g.relay f (g.tags f σ) (g.chart f σ K) (g.paint f σ Y) r)
      ≤ 6 * f.hop + ∑ t, ∑ i, g.traffic (K i) t := by
  change f.hop * uses (fun p : Relay c => g.courier f (g.returnTag f σ p.1)
      (g.anchored f σ p.1 K Y false) (g.anchored f σ p.1 K Y true) (r p.1) p.2) ≤ _
  rw [uses_pi (fun t => g.courier f (g.returnTag f σ t)
    (g.anchored f σ t K Y false) (g.anchored f σ t K Y true) (r t)), Finset.mul_sum]
  apply (Finset.sum_le_sum fun t _ => g.uses_courier ..).trans
  simp only [mask_mass, Finset.sum_add_distrib]
  simp; omega

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Data
