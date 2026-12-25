-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Coeff
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Hide

/-!
# Paying the box coefficients

Collapse all frames onto one; pay to tie prefixes
across move edges. Links tie for free because corresponding
endpoints coincide, and bridge ties are not asked for.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp
open scoped Classical

-- Large nested data types
set_option synthInstance.maxSize 2048

open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

namespace Data

variable {c : Scale} (g : Data c) (f : Focus c)

def pos (s : g.Vertex) : Point c.k := g.F.mark s.2

lemma pos_rail (j : g.Rung) (a : Dir c.k) (t : Bool) :
    g.pos (g.rail j a t) = g.layout.contact (!t, a.2) := by
  cases t <;> ext <;>
    simp [rail, pos, g.F.mark_plus, g.F.mark_minus, layout, Layout.contact, pole,
      PiLp.single_apply, mul_ite]

def rollView : View (Point c.k) (g.Rolls f) :=
  View.pi fun _ => View.pi fun a => View.pi fun t => View.atom (g.pos (g.ends a t)) _

lemma hide : Hide (g.rollView f) 0 :=
  Hide.piZero fun _ => Hide.piZero fun _ => Hide.piZero fun _ => Hide.atom ..

section Panel
variable {X : Type} [Finite X] (V : View (Point c.k) X)

private lemma product_free {I : Type} [Fintype I] {u : I → X → ℚ}
    (h : ∀ i, Paid V (u i) 0) : Paid V (fun x => ∏ i, u i x) 0 := by
  simpa using Paid.prod h

private lemma all_price {I : Type} [Fintype I] {P : I → X → Prop} {w : I → ℝ}
    (h : ∀ i, Paid V (fun x => check (P i x)) (w i)) :
    Paid V (fun x => check (∀ i, P i x)) (∑ i, w i) := by
  simpa only [← cast_sign_prod, check_prod] using Paid.prod h

private lemma all_free {I : Type} [Finite I] {P : I → X → Prop}
    (h : ∀ i, Paid V (fun x => check (P i x)) 0) :
    Paid V (fun x => check (∀ i, P i x)) 0 := by
  cases nonempty_fintype I
  simpa using all_price V h

variable {b : ℕ} (K : g.Keys f b)
    (Y : X → g.Rolls f)
    (hy : ∀ i a t, V.Has (g.pos (g.ends a t)) (fun x => Y x i a t))
include hy

private lemma tie_price (i : Slot f) (a : g.Edge) :
    Paid V (fun x => check (Tied (K i) (Y x i) a))
      (((K i).width a).val * dist (g.pos (g.ends a false)) (g.pos (g.ends a true))) := by
  let w := ((K i).width a).val
  let word (t : Bool) (x : X) : Bits w :=
    fun j => Y x i a t ⟨j.val, by omega⟩
  have r (t) : V.Has (g.pos (g.ends a t)) (word t) := by
    intro x y e
    unfold word
    funext j; exact congrFun (hy i a t e) _
  have charge := paidEq _ _ (r false) (r true)
  rw [show Nat.clog 2 (Nat.card (Bits w)) = w by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 := Nat.clog 2 (Nat.card (Fin w → Bool))
                                                  have q3 := @Nat.card_fun _ Bool (@Finite.of_fintype (Fin w) (Fin.fintype w))
                                                  have q4 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ q3))
                                                  have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                  let q6 := Oom.L ((K i).width a).val
                                                  have q7 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                  let q8 := Oom.L (Nat.clog 2 (Nat.card Bool ^ Nat.card (Fin w)))
                                                  have q9 := Oom.fuse_left _ _ _ _ _ _ q7 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  let q10 := Oom.L q2
                                                  have q11 := Oom.fuse_cancel _ _ _ _ _ _ q9 q10 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                  have q13 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                  have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                  have q16 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                  let q18 := Oom.L (Nat.clog 2 (Nat.card Bool) * Nat.card (Fin w))
                                                  let q19 := Oom.L (Nat.card (Fin w))
                                                  have q22 := fun (q17 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q18 (Oom.dot (Int.ofNat 1) q19 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2
                                                    (Nat.card Bool))) Oom.dotZ))))) (q20 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q18 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl)
                                                    (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q18 _ _ _ (@Oom.Order.step _ _ _ q19 _ _ rfl) rfl) q17) q20
                                                  have q23 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L (Nat.clog 2 (Nat.card Bool))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q24 := Oom.fuse_left _ _ _ _ _ _ q23 q19 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                  have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q18 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q27 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ Oom.card_bool))
                                                  have q28 := Oom.C.num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                  have q29 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q30 := Oom.fuse_cancel _ _ _ _ _ _ q29 (Oom.L (Nat.clog 2 2)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q31 := Oom.fuse_both _ _ _ _ _ _ q30 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                  have q32 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                  have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                  have q34 := Oom.fuse_pos _ _ _ _ _ _ q33 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                                                  have q35 := Oom.fuse_neg _ _ _ _ _ _ q31 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q34
                                                  have q36 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 2)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _
                                                    (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q28)) q35
                                                  have q37 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                  have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                  have q39 := Oom.fuse_pos _ _ _ _ _ _ q38 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q36)
                                                  have q40 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q41 := Oom.fuse_cancel _ _ _ _ _ _ q40 (Oom.L (Nat.clog 2 (Nat.card Bool))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q43 := Oom.fuse_neg _ _ _ _ _ _ q42 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q39
                                                  have q44 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (Nat.card Bool))) (Oom.dot (Int.ofNat 1) (Oom.L
                                                    (Nat.clog 2 2)) Oom.dotZ)))) _ q27 q43
                                                  have q45 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (Nat.clog 2 (Nat.card Bool))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                  have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                  have q47 := Oom.fuse_pos _ _ _ _ _ _ q46 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q44)
                                                  have q48 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin w))
                                                  have q49 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L w) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                  have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q51 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Eq.refl ℕ (((K i).width a).val)))
                                                  have q52 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L w) (Oom.dot (Int.ofNat 1) q6 Oom.dotZ))) q51
                                                  have q53 := Oom.fuse_pos _ _ _ _ _ _ q50 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q52
                                                  have q54 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.L w) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q55 := Oom.fuse_cancel _ _ _ _ _ _ q54 q19 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q56 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q57 := Oom.fuse_neg _ _ _ _ _ _ q56 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q53
                                                  have q58 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q19 (Oom.dot (Int.ofNat 1) (Oom.L w) Oom.dotZ)))) _ q48 q57
                                                  have q59 := Oom.fuse_left _ _ _ _ _ _ q14 (Oom.L (Nat.clog 2 (Nat.card Bool))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q60 := Oom.fuse_cancel _ _ _ _ _ _ q59 q19 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q62 := Oom.fuse_pos _ _ _ _ _ _ q61 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q47 (Oom.FM.Forward.toHolds _ _ q58)
                                                  have q63 := Oom.fuse_neg _ _ _ _ _ _ q26 rfl rfl rfl false false q62
                                                  have q64 := Oom.fuse_cancel _ _ _ _ _ _ q7 q18 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                  have q66 := Oom.fuse_both _ _ _ _ _ _ q14 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                                  have q67 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base (((K i).width a).val))
                                                  have q68 := Oom.fuse_pos _ _ _ _ _ _ q66 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q67
                                                  have q69 := Oom.fuse_neg _ _ _ _ _ _ q65 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q68
                                                  have q70 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q22 q63 q69)
                                                  have q71 := Oom.fuse_cancel _ _ _ _ _ _ q14 q18 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                  have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q73 := Oom.fuse_pos _ _ _ _ _ _ q72 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q70
                                                  have q74 := Oom.fuse_left _ _ _ _ _ _ q7 q18 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 q8 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q77 := Oom.fuse_neg _ _ _ _ _ _ q76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q73
                                                  have q78 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 (Oom.dot (Int.ofNat 1) q18 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                    (@Oom.C.pow _ _)) q77
                                                  have q79 := Oom.fuse_pos _ _ _ _ _ _ q16 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q78)
                                                  have q80 := Oom.fuse_neg _ _ _ _ _ _ q12 rfl rfl rfl false false q79
                                                  have q84 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q85 := Oom.fuse_left _ _ _ _ _ _ q84 (Oom.L w) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q86 := Oom.fuse_cancel _ _ _ _ _ _ q85 q10 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q87 := Oom.fuse_both _ _ _ _ _ _ q86 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q90 := fun (q88 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L w) (Oom.dot (Int.negSucc 0) q6 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                    (@Eq.refl ℕ (((K i).width a).val))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q6 _ _ _ rfl) q88)
                                                  have q91 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                  have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q94 := Oom.fuse_pos _ _ _ _ _ _ q93 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q90)
                                                  have q95 := Oom.fuse_neg _ _ _ _ _ _ q87 rfl rfl rfl true true q94
                                                  have q97 := Oom.fuse_cancel _ _ _ _ _ _ q91 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q98 := Oom.fuse_both _ _ _ _ _ _ q97 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q101 := fun (q1 : Nat.lt w q2) => have q83 := (fun (q81 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) (Oom.L w) Oom.dotZ)))) =>
                                                    And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q10 _ _ rfl) q81) :); have q96 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q83 q95) :);
                                                    have q99 := (Oom.fuse_pos _ _ _ _ _ _ q98 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero q96 :);
                                                    (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 (Oom.dot (Int.ofNat 1) q8 Oom.dotZ)))) _ q4 q80 q99 :)
                                                  let q104 := Oom.L (Nat.clog 2 (2 ^ w))
                                                  have q105 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (@card_bits w)))
                                                  have q107 := fun (q103 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) q104 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q105
                                                    (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q104 q10 _ _ rfl) q103)
                                                  have q108 := Oom.fuse_right _ _ _ _ _ _ q5 (Oom.L w) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q109 := Oom.fuse_left _ _ _ _ _ _ q108 q104 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                  have q110 := Oom.fuse_cancel _ _ _ _ _ _ q109 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                  have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                  have q114 := fun (q112 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q104 (Oom.dot (Int.negSucc 0) (Oom.L w) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                    (Oom.eq_bwd _ _ (Oom.C.two w))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q104 _ _ rfl) q112)
                                                  have q115 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L w) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                  have q116 := Oom.fuse_cancel _ _ _ _ _ _ q115 q104 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                  have q118 := Oom.fuse_pos _ _ _ _ _ _ q117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q114)
                                                  have q119 := Oom.fuse_neg _ _ _ _ _ _ q111 rfl rfl rfl false false q118
                                                  have q120 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q107 q119)
                                                  have q121 := Oom.fuse_cancel _ _ _ _ _ _ q115 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                  have q122 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                  have q123 := Oom.fuse_pos _ _ _ _ _ _ q122 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q120
                                                  have q124 := fun (q102 : Nat.lt q2 w) => And.left (Oom.Laws.L_ltRow _ _ q102) q123
                                                  exact Nat.le_antisymm (Nat.le_of_not_gt q101) (Nat.le_of_not_gt q124)), mul_comm] at charge
  refine charge.congr fun x => ?_
  have eq : word false x = word true x ↔ Tied (K i) (Y x i) a :=
    ⟨fun e j h => congrFun e ⟨_, h⟩, fun h => funext fun j => h _ j.isLt⟩
  simp only [check_cast, eq]

private lemma frames_price :
    Paid V (fun x => check (g.Frames f K (Y x))) (∑ i, g.movement (K i)) := by
  apply all_price
  intro i
  apply all_price
  intro a
  apply (tie_price g f V K Y hy i _).mono
  gcongr
  exact g.fare_mark ..

private lemma links_free :
    Paid V (fun x => check (∀ t, g.Links f K (Y x) t)) 0 := by
  apply all_free
  intro t
  apply all_free
  intro i
  apply all_free
  intro a
  apply (tie_price g f V K Y hy i _).mono
  rw [show g.pos (g.ends (g.link t a) false) = g.pos (g.ends (g.link t a) true) from rfl,
    dist_self, mul_zero]

private lemma panel_price {D : Type} (l : g.Layer f D b)
    (z : X → l.Assign) (hz : ∀ i a t,
      V.Has (g.pos ((l.r i).edge a t)) (fun x => z x i a t)) :
    Paid V (fun x => l.panel (z x) K (Y x)) (∑ i, g.movement (K i)) := by
  simp only [Layer.panel, SignType.coe_mul, cast_sign_prod]
  rw [← zero_add (∑ i, g.movement (K i)), ← add_zero (0 + _)]
  refine Paid.mul (Paid.mul ?_ (frames_price g f V K Y hy)) (links_free g f V K Y hy)
  apply Paid.mul_left
  apply product_free
  intro s
  apply product_free
  intro i
  apply Paid.here (g.pos s)
  intro x x' r
  apply congrArg (fun z : SignType => (z : ℚ))
  apply signet_local
  · rintro a t rfl; exact hz _ _ _ r
  · rintro a t rfl; exact hy _ _ _ r

end Panel

variable (π : Perm f)

private lemma see₁ (i : Slot f) (a : Demand₁ c.k) (t : Bool) :
    (boxView g.layout f).Has (g.pos ((g.order₁ f).edge a t))
      (fun x => g.pins₁ f x π i a t) := by
  intro x y r
  cases a with
  | inl a =>
    have eq : x.1 = y.1 := r.1 g.F.mark_center
    cases t
    · exact congrArg (fun c => c.src i) eq
    · exact congrArg (fun c => c.tgt (π i)) eq
  | inr a =>
    have eq : x.2 (!t, a.2) = y.2 (!t, a.2) := r.2 _ (g.pos_rail g.first a t)
    funext j
    exact congrFun eq _

variable [PairAPI] (K : g.Book₁ f) (H : g.Book₂ f)

/-- Phase 2 pins local. In particular a diagonal endpoint
coincides with the bridge endpoint used. -/
private lemma see₂ (i : Slot f) (a : g.Demand₂) (t : Bool) :
    ((boxView g.layout f).prod (g.rollView f)).Has
      (g.pos (((g.inner f K).r i).edge a t))
      (fun x => g.pins₂ f x.1 π K x.2 i a t) := by
  intro x y r
  rcases a with ⟨a, j⟩ | ⟨j, a⟩
  · let u := (g.step f π K ^ j.val) i
    have eq : x.2 u (g.bridge a) t = y.2 u (g.bridge a) t := r.2 _ _ _ rfl
    funext b
    exact congrArg (fun z => g.frag f (K u) a j z b.val) eq
  · have eq : x.1.2 (!t, a.2) = y.1.2 (!t, a.2) := r.1.2 _ (g.pos_rail j a t)
    funext b
    exact congrFun eq _

/-- Sum over endpoint guesses already with both phases, paying movement. -/
lemma raw_price : Paid (boxView g.layout f)
    (fun x => g.raw f x π K H) (g.moves f K H) := by
  have p : Paid (((boxView g.layout f).prod (g.rollView f)).prod (g.rollView f))
      (fun x => g.ink f x.1.1 π K H x.1.2 x.2) (g.moves f K H) := by
    simp only [ink, moves, SignType.coe_mul]
    apply Paid.mul
    · refine panel_price g f _ K _ ?_ _ _ ?_
      · exact fun _ _ _ _ _ r => r.1.2 _ _ _ rfl
      · exact fun i a t _ _ r => see₁ g f π i a t r.1.1
    · refine panel_price g f _ H _ ?_ _ _ ?_
      · exact fun _ _ _ _ _ r => r.2 _ _ _ rfl
      · exact fun i a t _ _ r => see₂ g f π K i a t r.1
  exact (g.hide f).free ((g.hide f).free p)

lemma raw_zero (inv : ¬ (g.Valid₁ f K ∧ g.Valid₂ f K H)) (x) :
    g.raw f x π K H = 0 := by
  rcases not_and_or.mp inv with i | i
  · simp [raw, ink, fun z Y => (g.outer f).panel_zero z K Y i]
  · simp [raw, ink, fun z Z => (g.inner f K).panel_zero z H Z i]

/-- Insert permutation and score tests. Enforcing the score allows
pricing at the target purse bound. -/
lemma insert_price (s : BoxScore f) : Paid (boxView g.layout f)
    (fun x => if g.Matches f x π ∧ s = g.score f K H then g.raw f x π K H else 0)
    (g.purse f s) := by
  by_cases v : g.Valid₁ f K ∧ g.Valid₂ f K H
  · by_cases eq : s = g.score f K H
    · subst s
      have t : Paid (boxView g.layout f) (fun x => if g.Matches f x π then 1 else 0) 0 := by
        apply Paid.here 0
        intro x y r
        simp [Matches, show x.1 = y.1 from r.1 rfl]
        split <;> simp_all
      apply Paid.mono _ (g.moves_le f K H v.1 v.2)
      simpa [ite_mul] using t.mul (g.raw_price f π K H)
    · simp [eq, Paid.zero]
  · simp [g.raw_zero f π K H v, Paid.zero]

omit [PairAPI] in
private lemma rad (q) (h : q ∈ (boxView g.layout f).supp) :
    dist q 0 ≤ g.layout.M := by
  rw [dist_zero_right]
  obtain ⟨x, y, r⟩ := h
  by_contra! far
  apply r
  constructor
  · rintro rfl
    rw [norm_zero] at far
    exact False.elim ((not_lt_of_ge (by positivity)) far)
  · rintro t rfl
    rw [Layout.contact_norm] at far
    exact False.elim (lt_irrefl _ far)

omit [PairAPI] in
set_option maxHeartbeats 4000000 in
private lemma tax : (8 * (c.k : ℝ) * g.layout.M) *
    Nat.clog 2 (Nat.card (Perm f × g.Book₁ f × g.Book₂ f)) ≤ f.hop := by
  have pi : Nat.card (Perm f) ≤ 2 ^ width (Slot f → Slot f) :=
    (Nat.card_le_card_of_injective (fun π : Perm f => (π : Slot f → Slot f))
      DFunLike.coe_injective).trans (Bus.card _)
  norm_cast
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := 8 * c.k * (layout g).M
   let q3 := g.F
   let q4 := q3.m
   let q5 := q4 + 1
   let q6 := Nat.clog 2 (Nat.card (Perm f × (Fin f.b → Key ((Fin q5 × q3.Site × q3.Site ⊕ Bool × Fin q4 × q3.Site) ⊕ Bool × Fin c.k) (spool f) (book₁ f)) × (Fin f.b → Key
     ((Fin q5 × q3.Site × q3.Site ⊕ Bool × Fin q4 × q3.Site) ⊕ Bool × Fin c.k) (spool f) (book₂ f))))
   let q7 := q2 * q6
   let q9 := 2 ^ f.bits
   let q10 := Oom.dot (Int.ofNat 1) (Oom.V q9) Oom.dotZ
   let q11 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) Oom.dotU q10
   let q13 := Oom.dot (Int.negSucc 0) (Oom.V q9) Oom.dotZ
   have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000104999999999999999999999999999999999999999999999999999998999999999999999998999999999999999996)
   have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 (Oom.V q9) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q18 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000104999999999999999999999999999999999999999999999999999998999999999999999998999999999999999995)
   have q19 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.negSucc 104999999999999999999999999999999999999999999999999999998999999999999999998999999999999999995)
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q18
   have q23 := fun (q8 : Oom.Miss false q11 → False) (q12 : Oom.Miss true (Oom.dot (Int.negSucc 104999999999999999999999999999999999999999999999999999998999999999999999998999999999999999995) Oom.dotU q13) → False) => have q21 := (fun
     (q15 : Oom.Holds false q11) => have q20 := (Oom.fuse_pos _ _ _ _ _ _ q19 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q15 :); (q12 q20 :) :);
     (Oom.pivot _ _ (fun (q14 : Oom.Miss false q11) => q8 q14) q21 :)
   let q25 := Oom.V c.M
   let q26 := Oom.dot (Int.ofNat 1) q25 Oom.dotZ
   let q27 := Oom.dot (Int.negSucc 999999999999999999) Oom.dotU q26
   have q32 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q33 := Oom.fuse_left _ _ _ _ _ _ q32 (Oom.V q9) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q34 := Oom.fuse_cancel _ _ _ _ _ _ q33 q25 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
     (Int.ofNat 0))
   have q35 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
   have q36 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999)
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q35
   have q40 := fun (q24 : Oom.Miss false q27 → False) (q28 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q25 q10)) → False) (q29 : Oom.Miss false q11) => have q38 := (fun
     (q31 : Oom.Holds false q27) => have q37 := (Oom.fuse_pos _ _ _ _ _ _ q36 rfl rfl rfl false _ q29 q31 :); (q28 q37 :) :); (Oom.pivot _ _ (fun (q30 : Oom.Miss false q27) => q24 q30) q38 :)
   have q43 := fun (q41 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q25 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q25 _ _ rfl) q41)
   have q44 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q45 := Oom.fuse_left _ _ _ _ _ _ q44 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q46 := Oom.fuse_cancel _ _ _ _ _ _ q45 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q47 := Oom.fuse_both _ _ _ _ _ _ q46 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
   have q48 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
   have q49 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q48)
   have q50 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q52 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
   have q53 := Oom.fuse_pos _ _ _ _ _ _ q52 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q49
   have q54 := Oom.fuse_neg _ _ _ _ _ _ q47 rfl rfl rfl false false q53
   let q56 := Oom.V c.R0
   let q57 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q56 (Oom.dot (Int.negSucc 999999999999999999) q25 Oom.dotZ))
   have q62 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q63 := Oom.fuse_left _ _ _ _ _ _ q62 (Oom.V q9) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q64 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
   have q65 := Oom.fuse_right _ _ _ _ _ _ q63 q25 (Int.negSucc 999999999999999999)
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q64
   have q66 := Oom.fuse_cancel _ _ _ _ _ _ q65 q56 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q67 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q71 := fun (q55 : Oom.Miss false q57 → False) (q58 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q56 q10)) → False) (q59 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q25 q10))) => have q69 := (fun (q61 : Oom.Holds false q57) =>
     have q68 := (Oom.fuse_pos _ _ _ _ _ _ q67 rfl rfl rfl false _ q59 q61 :); (q58 q68 :) :); (Oom.pivot _ _ (fun (q60 : Oom.Miss false q57) => q55 q60) q69 :)
   have q74 := fun (q72 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q56 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.M)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q56 _ _ rfl) q72)
   have q75 := Oom.fuse_right _ _ _ _ _ _ q44 q25 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q76 := Oom.fuse_left _ _ _ _ _ _ q75 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 q56 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q79 := Oom.fuse_cancel _ _ _ _ _ _ q50 q25 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q80 := Oom.fuse_cancel _ _ _ _ _ _ q79 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q82 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.M)) (Oom.dot (Int.negSucc 999999999999999999) q25 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q83 := Oom.fuse_pos _ _ _ _ _ _ q81 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q82
   have q84 := Oom.fuse_neg _ _ _ _ _ _ q78 rfl rfl rfl false false q83
   let q86 := Oom.V c.R
   let q87 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q86 (Oom.dot (Int.negSucc 999999999999999999) q56 Oom.dotZ))
   have q92 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q93 := Oom.fuse_left _ _ _ _ _ _ q92 (Oom.V q9) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q94 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
   have q95 := Oom.fuse_right _ _ _ _ _ _ q93 q56 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q94
   have q96 := Oom.fuse_cancel _ _ _ _ _ _ q95 q86 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q101 := fun (q85 : Oom.Miss false q87 → False) (q88 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q86 q10)) → False) (q89 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q56 q10))) => have q99 := (fun (q91 : Oom.Holds false q87) =>
     have q98 := (Oom.fuse_pos _ _ _ _ _ _ q97 rfl rfl rfl false _ q89 q91 :); (q88 q98 :) :); (Oom.pivot _ _ (fun (q90 : Oom.Miss false q87) => q85 q90) q99 :)
   have q104 := fun (q102 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q86 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.R0)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q86 _ _ rfl) q102)
   have q105 := Oom.fuse_right _ _ _ _ _ _ q44 q56 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q106 := Oom.fuse_left _ _ _ _ _ _ q105 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q107 := Oom.fuse_cancel _ _ _ _ _ _ q106 q86 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q108 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q109 := Oom.fuse_cancel _ _ _ _ _ _ q50 q56 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q110 := Oom.fuse_cancel _ _ _ _ _ _ q109 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q111 := Oom.fuse_both _ _ _ _ _ _ q110 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q112 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R0)) (Oom.dot (Int.negSucc 999999999999999999) q56 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q113 := Oom.fuse_pos _ _ _ _ _ _ q111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q112
   have q114 := Oom.fuse_neg _ _ _ _ _ _ q108 rfl rfl rfl false false q113
   let q116 := Oom.V c.dS
   let q117 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q116 (Oom.dot (Int.negSucc 999999999999999999) q86 Oom.dotZ))
   have q122 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q123 := Oom.fuse_left _ _ _ _ _ _ q122 (Oom.V q9) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q124 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
   have q125 := Oom.fuse_right _ _ _ _ _ _ q123 q86 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q124
   have q126 := Oom.fuse_cancel _ _ _ _ _ _ q125 q116 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q127 := Oom.fuse_both _ _ _ _ _ _ q126 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q131 := fun (q115 : Oom.Miss false q117 → False) (q118 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q116 q10)) → False) (q119 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q86 q10))) => have q129 := (fun (q121 : Oom.Holds false q117) =>
     have q128 := (Oom.fuse_pos _ _ _ _ _ _ q127 rfl rfl rfl false _ q119 q121 :); (q118 q128 :) :); (Oom.pivot _ _ (fun (q120 : Oom.Miss false q117) => q115 q120) q129 :)
   have q134 := fun (q132 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q116 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.R)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q116 _ _ rfl) q132)
   have q135 := Oom.fuse_right _ _ _ _ _ _ q44 q86 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q136 := Oom.fuse_left _ _ _ _ _ _ q135 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q137 := Oom.fuse_cancel _ _ _ _ _ _ q136 q116 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q139 := Oom.fuse_cancel _ _ _ _ _ _ q50 q86 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q140 := Oom.fuse_cancel _ _ _ _ _ _ q139 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q142 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R)) (Oom.dot (Int.negSucc 999999999999999999) q86 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q143 := Oom.fuse_pos _ _ _ _ _ _ q141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q142
   have q144 := Oom.fuse_neg _ _ _ _ _ _ q138 rfl rfl rfl false false q143
   let q146 := Oom.V c.S
   let q147 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q146 (Oom.dot (Int.negSucc 999999999999999999) q116 Oom.dotZ))
   have q152 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q153 := Oom.fuse_left _ _ _ _ _ _ q152 (Oom.V q9) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q154 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
   have q155 := Oom.fuse_right _ _ _ _ _ _ q153 q116 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q154
   have q156 := Oom.fuse_cancel _ _ _ _ _ _ q155 q146 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q157 := Oom.fuse_both _ _ _ _ _ _ q156 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q161 := fun (q145 : Oom.Miss false q147 → False) (q148 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q146 q10)) → False)
     (q149 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q116 q10))) => have q159 := (fun (q151 : Oom.Holds false q147) =>
     have q158 := (Oom.fuse_pos _ _ _ _ _ _ q157 rfl rfl rfl false _ q149 q151 :); (q148 q158 :) :); (Oom.pivot _ _ (fun (q150 : Oom.Miss false q147) => q145 q150) q159 :)
   have q164 := fun (q162 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q146 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dS)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q146 _ _ rfl) q162)
   have q165 := Oom.fuse_right _ _ _ _ _ _ q44 q116 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q166 := Oom.fuse_left _ _ _ _ _ _ q165 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q167 := Oom.fuse_cancel _ _ _ _ _ _ q166 q146 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q168 := Oom.fuse_both _ _ _ _ _ _ q167 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q169 := Oom.fuse_cancel _ _ _ _ _ _ q50 q116 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q172 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dS)) (Oom.dot (Int.negSucc 999999999999999999) q116 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q173 := Oom.fuse_pos _ _ _ _ _ _ q171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q172
   have q174 := Oom.fuse_neg _ _ _ _ _ _ q168 rfl rfl rfl false false q173
   let q176 := Oom.V c.dp
   let q177 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q176 (Oom.dot (Int.negSucc 999999999999999999) q146 Oom.dotZ))
   have q182 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q183 := Oom.fuse_left _ _ _ _ _ _ q182 (Oom.V q9) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q184 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
   have q185 := Oom.fuse_right _ _ _ _ _ _ q183 q146 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q184
   have q186 := Oom.fuse_cancel _ _ _ _ _ _ q185 q176 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q191 := fun (q175 : Oom.Miss false q177 → False) (q178 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999) q176 q10)) → False) (q179 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q146 q10))) => have q189 := (fun (q181 : Oom.Holds false q177) =>
     have q188 := (Oom.fuse_pos _ _ _ _ _ _ q187 rfl rfl rfl false _ q179 q181 :); (q178 q188 :) :); (Oom.pivot _ _ (fun (q180 : Oom.Miss false q177) => q175 q180) q189 :)
   have q194 := fun (q192 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q176 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q176 _ _ rfl) q192)
   have q195 := Oom.fuse_right _ _ _ _ _ _ q44 q146 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q196 := Oom.fuse_left _ _ _ _ _ _ q195 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q197 := Oom.fuse_cancel _ _ _ _ _ _ q196 q176 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q198 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q199 := Oom.fuse_cancel _ _ _ _ _ _ q50 q146 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q200 := Oom.fuse_cancel _ _ _ _ _ _ q199 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q201 := Oom.fuse_both _ _ _ _ _ _ q200 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q202 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot (Int.negSucc 999999999999999999) q146 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q203 := Oom.fuse_pos _ _ _ _ _ _ q201 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q202
   have q204 := Oom.fuse_neg _ _ _ _ _ _ q198 rfl rfl rfl false false q203
   let q206 := Oom.V c.s
   let q207 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q206 (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999) q176 Oom.dotZ))
   have q212 := Oom.fuse_left _ _ _ _ _ _ q50 (Oom.V q9) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q213 := Oom.fuse_right _ _ _ _ _ _ q212 q176 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
   have q214 := Oom.fuse_cancel _ _ _ _ _ _ q213 q206 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q215 := Oom.fuse_both _ _ _ _ _ _ q214 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q219 := fun (q205 : Oom.Miss false q207 → False) (q208 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q206 q10)) → False) (q209 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999) q176 q10))) => have q217 := (fun (q211 : Oom.Holds false q207) => have q216 := (Oom.fuse_pos _ _ _ _ _ _ q215 rfl rfl rfl false _ q209 q211 :); (q208 q216 :) :);
     (Oom.pivot _ _ (fun (q210 : Oom.Miss false q207) => q205 q210) q217 :)
   let q221 := Oom.V (shield 1000000000000000000 * c.dT)
   have q223 := fun (q220 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q206 (Oom.dot (Int.negSucc 0) q221 Oom.dotZ)))) => Oom.Laws.V_le _ _ (s_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q221 q206 _ _ rfl) q220)
   have q224 := Oom.fuse_right _ _ _ _ _ _ q44 q176 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
   have q225 := Oom.fuse_left _ _ _ _ _ _ q224 q221 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q226 := Oom.fuse_cancel _ _ _ _ _ _ q225 q206 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q227 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q228 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
   have q229 := Oom.fuse_right _ _ _ _ _ _ q228 q176 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
   have q230 := Oom.fuse_left _ _ _ _ _ _ q229 (Oom.V c.dT) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
   have q231 := Oom.fuse_cancel _ _ _ _ _ _ q230 q221 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q232 := Oom.fuse_both _ _ _ _ _ _ q231 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q234 := Oom.V (shield 1000000000000000000 * c.dJ)
   have q236 := fun (q233 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dT) (Oom.dot (Int.negSucc 0) q234 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q234 _ _ _ rfl) q233)
   have q237 := Oom.fuse_right _ _ _ _ _ _ q44 q176 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
   have q238 := Oom.fuse_left _ _ _ _ _ _ q237 q234 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q239 := Oom.fuse_cancel _ _ _ _ _ _ q238 (Oom.V c.dT) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q240 := Oom.fuse_both _ _ _ _ _ _ q239 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q241 := Oom.fuse_right _ _ _ _ _ _ q228 q176 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q242 := Oom.fuse_left _ _ _ _ _ _ q241 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q243 := Oom.fuse_cancel _ _ _ _ _ _ q242 q234 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q244 := Oom.fuse_both _ _ _ _ _ _ q243 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q247 := fun (q245 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q245)
   have q248 := Oom.fuse_right _ _ _ _ _ _ q44 q176 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q249 := Oom.fuse_left _ _ _ _ _ _ q248 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q250 := Oom.fuse_cancel _ _ _ _ _ _ q249 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q251 := Oom.fuse_both _ _ _ _ _ _ q250 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q252 := Oom.fuse_cancel _ _ _ _ _ _ q50 q176 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q253 := Oom.fuse_cancel _ _ _ _ _ _ q252 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q254 := Oom.fuse_both _ _ _ _ _ _ q253 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q255 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot (Int.negSucc 999999999999999999) q176 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q256 := Oom.fuse_pos _ _ _ _ _ _ q254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q255
   have q257 := Oom.fuse_neg _ _ _ _ _ _ q251 rfl rfl rfl false false q256
   have q258 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q247 q257)
   have q259 := Oom.fuse_cancel _ _ _ _ _ _ q252 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q260 := Oom.fuse_both _ _ _ _ _ _ q259 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q261 := Oom.fuse_pos _ _ _ _ _ _ q260 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q258
   have q262 := Oom.fuse_neg _ _ _ _ _ _ q244 rfl rfl rfl false false q261
   have q263 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q234 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q262
   have q264 := Oom.fuse_cancel _ _ _ _ _ _ q50 q176 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
   have q265 := Oom.fuse_cancel _ _ _ _ _ _ q264 q234 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q267 := Oom.fuse_pos _ _ _ _ _ _ q266 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q263)
   have q268 := Oom.fuse_neg _ _ _ _ _ _ q240 rfl rfl rfl false false q267
   have q269 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q236 q268)
   have q270 := Oom.fuse_cancel _ _ _ _ _ _ q264 (Oom.V c.dT) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q271 := Oom.fuse_both _ _ _ _ _ _ q270 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q272 := Oom.fuse_pos _ _ _ _ _ _ q271 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q269
   have q273 := Oom.fuse_neg _ _ _ _ _ _ q232 rfl rfl rfl false false q272
   have q274 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q221 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dT) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q273
   have q275 := Oom.fuse_cancel _ _ _ _ _ _ q50 q176 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
   have q276 := Oom.fuse_cancel _ _ _ _ _ _ q275 q221 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q277 := Oom.fuse_both _ _ _ _ _ _ q276 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q278 := Oom.fuse_pos _ _ _ _ _ _ q277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q274)
   have q279 := Oom.fuse_neg _ _ _ _ _ _ q227 rfl rfl rfl false false q278
   let q281 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V f.d) (Oom.dot (Int.negSucc 0) q206 Oom.dotZ))
   have q286 := Oom.fuse_right _ _ _ _ _ _ q212 q206 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q287 := Oom.fuse_cancel _ _ _ _ _ _ q286 (Oom.V f.d) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q288 := Oom.fuse_both _ _ _ _ _ _ q287 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q292 := fun (q280 : Oom.Miss false q281 → False) (q282 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V f.d) q10)) → False) (q283 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q206 q10))) => have q290 := (fun (q285 : Oom.Holds false q281) => have q289 := (Oom.fuse_pos _ _ _ _ _ _ q288 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q283 q285 :); (q282 q289 :) :);
     (Oom.pivot _ _ (fun (q284 : Oom.Miss false q281) => q280 q284) q290 :)
   have q295 := fun (q293 : Oom.Miss false q281) => Oom.Laws.V_le _ _ (@Focus.d_low c f) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q206 _ _ _ rfl) q293)
   have q296 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (@Focus.binary c f))
   have q297 := Oom.combine _ _ _ q219 (Oom.FM.Forward.lift1 _ _ q223 q279) (Oom.combine _ _ _ q292 q295 q296)
   have q298 := Oom.combine _ _ _ q191 (Oom.FM.Forward.lift1 _ _ q194 q204) q297
   have q299 := Oom.combine _ _ _ q161 (Oom.FM.Forward.lift1 _ _ q164 q174) q298
   have q300 := Oom.combine _ _ _ q131 (Oom.FM.Forward.lift1 _ _ q134 q144) q299
   have q301 := Oom.combine _ _ _ q101 (Oom.FM.Forward.lift1 _ _ q104 q114) q300
   have q302 := Oom.combine _ _ _ q71 (Oom.FM.Forward.lift1 _ _ q74 q84) q301
   have q303 := Oom.combine _ _ _ q40 (Oom.FM.Forward.lift1 _ _ q43 q54) q302
   have q309 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q310 := Oom.fuse_left _ _ _ _ _ _ q309 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q311 := Oom.fuse_cancel _ _ _ _ _ _ q310 q25 (Int.negSucc 104999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q312 := @Eq.refl ℤ (Int.negSucc 105000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q313 := Oom.fuse_both _ _ _ _ _ _ q311 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q312
   have q316 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 103999999999999999999999999999999999999999999999999999998999999999999999999) (Int.ofNat 103999999999999999999999999999999999999999999999999999998999999999999999998999999999999999996)
   have q317 := Oom.fuse_cancel _ _ _ _ _ _ q316 q25 (Int.negSucc 103999999999999999999999999999999999999999999999999999998999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q318 := @Eq.refl ℤ (Int.negSucc 103999999999999999999999999999999999999999999999999999998999999999999999998999999999999999995)
   have q319 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 0) q318
   have q321 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104999999999999999999999999999999999999999999999999999998999999999999999999) (Int.ofNat 1)
   have q322 := Oom.fuse_left _ _ _ _ _ _ q321 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 q25 (Int.negSucc 104999999999999999999999999999999999999999999999999999998999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q324 := @Eq.refl ℤ (Int.negSucc 104999999999999999999999999999999999999999999999999999998999999999999999998999999999999999995)
   have q325 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999999999999999999999999999999999999998999999999999999998999999999999999995) q324
   have q327 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104999999999999999999999999999999999999999999999999999998999999999999999999) (Int.ofNat 104999999999999999999999999999999999999999999999999999998999999999999999998999999999999999991)
   have q328 := Oom.fuse_cancel _ _ _ _ _ _ q327 q25 (Int.negSucc 104999999999999999999999999999999999999999999999999999998999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q329 := @Eq.refl ℤ (Int.negSucc 104999999999999999999999999999999999999999999999999999998999999999999999998999999999999999990)
   have q330 := Oom.fuse_both _ _ _ _ _ _ q328 Oom.dotU (Int.ofNat 9) (Int.negSucc 999999999999999999) (Int.negSucc 0) q329
   have q332 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104999999999999999998999999999999999999999999999999999998999999999999999998) (Int.ofNat 104999999999999999998999999999999999999999999999999999998999999999999999997999999999999999975)
   have q333 := Oom.fuse_cancel _ _ _ _ _ _ q332 q25 (Int.negSucc 104999999999999999998999999999999999999999999999999999998999999999999999997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q334 := @Eq.refl ℤ (Int.negSucc 104999999999999999998999999999999999999999999999999999998999999999999999997999999999999999974)
   have q335 := Oom.fuse_both _ _ _ _ _ _ q333 Oom.dotU (Int.ofNat 25) (Int.negSucc 999999999999999999) (Int.negSucc 0) q334
   have q337 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104999999999999999999999999999999999999999999999999999995999999999999999999) (Int.ofNat 104999999999999999999999999999999999999999999999999999995999999999999999998999999999999999989)
   have q338 := Oom.fuse_cancel _ _ _ _ _ _ q337 q25 (Int.negSucc 104999999999999999999999999999999999999999999999999999995999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q339 := @Eq.refl ℤ (Int.negSucc 104999999999999999999999999999999999999999999999999999995999999999999999998999999999999999988)
   have q340 := Oom.fuse_both _ _ _ _ _ _ q338 Oom.dotU (Int.ofNat 11) (Int.negSucc 999999999999999999) (Int.negSucc 0) q339
   have q342 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104999999999999999998999999999999999999999999999999999995999999999999999998) (Int.ofNat 104999999999999999998999999999999999999999999999999999995999999999999999997999999999999999973)
   have q343 := Oom.fuse_cancel _ _ _ _ _ _ q342 q25 (Int.negSucc 104999999999999999998999999999999999999999999999999999995999999999999999997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q344 := @Eq.refl ℤ (Int.negSucc 104999999999999999998999999999999999999999999999999999995999999999999999997999999999999999972)
   have q345 := Oom.fuse_both _ _ _ _ _ _ q343 Oom.dotU (Int.ofNat 27) (Int.negSucc 999999999999999999) (Int.negSucc 0) q344
   have q347 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104999999999999999998999999999999999999999999999999999998999999999999999999) (Int.ofNat 104999999999999999998999999999999999999999999999999999998999999999999999998999999999999999980)
   have q348 := Oom.fuse_cancel _ _ _ _ _ _ q347 q25 (Int.negSucc 104999999999999999998999999999999999999999999999999999998999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q349 := @Eq.refl ℤ (Int.negSucc 104999999999999999998999999999999999999999999999999999998999999999999999998999999999999999979)
   have q350 := Oom.fuse_both _ _ _ _ _ _ q348 Oom.dotU (Int.ofNat 20) (Int.negSucc 999999999999999999) (Int.negSucc 0) q349
   have q352 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104999999999999999999999999999999999998999999999999999998999999999999999999) (Int.ofNat 104999999999999999999999999999999999998999999999999999998999999999999999998999999999999999980)
   have q353 := Oom.fuse_cancel _ _ _ _ _ _ q352 q25 (Int.negSucc 104999999999999999999999999999999999998999999999999999998999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q354 := @Eq.refl ℤ (Int.negSucc 104999999999999999999999999999999999998999999999999999998999999999999999998999999999999999979)
   have q355 := Oom.fuse_both _ _ _ _ _ _ q353 Oom.dotU (Int.ofNat 20) (Int.negSucc 999999999999999999) (Int.negSucc 0) q354
   have q357 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9545454545454545454545454545454545454545454545454545454090909090909090909) (Int.ofNat 9545454545454545454545454545454545454545454545454545454090909090909090908999999999999999998)
   have q358 := Oom.fuse_cancel _ _ _ _ _ _ q357 q25 (Int.negSucc 9545454545454545454545454545454545454545454545454545454090909090909090908) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q359 := @Eq.refl ℤ (Int.negSucc 9545454545454545454545454545454545454545454545454545454090909090909090908999999999999999997)
   have q360 := Oom.fuse_both _ _ _ _ _ _ q358 Oom.dotU (Int.ofNat 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q359
   have q365 := fun (q304 : Oom.Miss false q27 → False) (q305 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999999999999999999999999999999999999999999999999999999999) q25 q13)) → Oom.Miss true
     (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 103999999999999999999999999999999999999999999999999999998999999999999999998) q25 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999999999999999999999999999999999999999998999999999999999998) q25 q13)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999999999999999999999999999999999999999998999999999999999998) q25 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999998999999999999999999999999999999999998999999999999999997) q25 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999999999999999999999999999999999999999995999999999999999998) q25 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 27) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999998999999999999999999999999999999999995999999999999999997) q25 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999998999999999999999999999999999999999998999999999999999998) q25 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999999999999999999999998999999999999999998999999999999999998) q25 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
     (Int.negSucc 9545454545454545454545454545454545454545454545454545454090909090909090908) q25 Oom.dotZ)) → False) (q306 : Oom.Miss true (Oom.dot
     (Int.negSucc 104999999999999999999999999999999999999999999999999999998999999999999999998999999999999999995) Oom.dotU q13)) => have q314 := (Oom.weaken true true
     (Int.negSucc 105000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 104999999999999999999999999999999999999999999999999999998999999999999999998999999999999999995) q13 rfl q306 :);
     have q363 := (fun (q308 : Oom.Holds false q27) => have q315 := (Oom.fuse_pos _ _ _ _ _ _ q313 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q314 q308 :); have q320 := (Oom.fuse_pos _ _ _ _ _ _ q319
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q308 :); have q326 := (Oom.fuse_pos _ _ _ _ _ _ q325 rfl rfl rfl true _ q306 q308 :);
     have q331 := (Oom.fuse_pos _ _ _ _ _ _ q330 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q308 :); have q336 := (Oom.fuse_pos _ _ _ _ _ _ q335 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q308 :); have q341 := (Oom.fuse_pos _ _ _ _ _ _ q340 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q308 :); have q346 := (Oom.fuse_pos _ _ _ _ _ _ q345 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q308 :);
     have q351 := (Oom.fuse_pos _ _ _ _ _ _ q350 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q308 :); have q356 := (Oom.fuse_pos _ _ _ _ _ _ q355 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q308 :); have q361 := (Oom.fuse_pos _ _ _ _ _ _ q360 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q308 :); (q305 q315 q320 q326 q331 q336 q341 q346 q351 q356 q361 :) :); (Oom.pivot _ _ (fun (q307 : Oom.Miss false q27) => q304 q307) q363 :)
   let q368 := Oom.dot (Int.ofNat 1) q25 q13
   let q369 := Oom.dot (Int.ofNat 2) q25 Oom.dotZ
   have q382 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q383 := Oom.fuse_left _ _ _ _ _ _ q382 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q384 := @Eq.refl ℤ (Int.negSucc 104999999999999999999999999999999999999999999999999999999999999999999999999)
   have q385 := Oom.fuse_right _ _ _ _ _ _ q383 q25 (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999999999999999999999999999999999999999999999999999999999) q384
   have q386 := Oom.fuse_cancel _ _ _ _ _ _ q385 q56 (Int.negSucc 104999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q387 := Oom.fuse_both _ _ _ _ _ _ q386 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q389 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
   have q390 := @Eq.refl ℤ (Int.negSucc 103999999999999999999999999999999999999999999999999999998999999999999999998)
   have q391 := Oom.fuse_both _ _ _ _ _ _ q389 q25 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999998999999999999999998) q390
   have q392 := Oom.fuse_cancel _ _ _ _ _ _ q391 q56 (Int.negSucc 103999999999999999999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q393 := Oom.fuse_both _ _ _ _ _ _ q392 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q395 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
   have q396 := Oom.fuse_left _ _ _ _ _ _ q395 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q397 := @Eq.refl ℤ (Int.negSucc 104999999999999999999999999999999999999999999999999999998999999999999999998)
   have q398 := Oom.fuse_both _ _ _ _ _ _ q396 q25 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999999999999999999999999999999999999998999999999999999998) q397
   have q399 := Oom.fuse_cancel _ _ _ _ _ _ q398 q56 (Int.negSucc 104999999999999999999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q400 := Oom.fuse_both _ _ _ _ _ _ q399 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) rfl
   have q402 := Oom.fuse_both _ _ _ _ _ _ q395 q25 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999999999999999999999999999999999999998999999999999999998) rfl
   have q403 := Oom.fuse_cancel _ _ _ _ _ _ q402 q56 (Int.negSucc 104999999999999999999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q404 := Oom.fuse_both _ _ _ _ _ _ q403 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q406 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104999999999999999998999999999999999999999999999999999999) (Int.ofNat 1)
   have q407 := @Eq.refl ℤ (Int.negSucc 104999999999999999998999999999999999999999999999999999998999999999999999997)
   have q408 := Oom.fuse_both _ _ _ _ _ _ q406 q25 (Int.ofNat 2) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999998999999999999999999999999999999999998999999999999999997) q407
   have q409 := Oom.fuse_cancel _ _ _ _ _ _ q408 q56 (Int.negSucc 104999999999999999998999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q410 := Oom.fuse_both _ _ _ _ _ _ q409 Oom.dotU (Int.ofNat 25) (Int.ofNat 0) (Int.ofNat 25) (@Eq.refl ℤ (Int.ofNat 25))
   have q412 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104999999999999999999999999999999999999999999999999999996) (Int.ofNat 1)
   have q413 := @Eq.refl ℤ (Int.negSucc 104999999999999999999999999999999999999999999999999999995999999999999999998)
   have q414 := Oom.fuse_both _ _ _ _ _ _ q412 q25 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999999999999999999999999999999999999995999999999999999998) q413
   have q415 := Oom.fuse_cancel _ _ _ _ _ _ q414 q56 (Int.negSucc 104999999999999999999999999999999999999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q416 := Oom.fuse_both _ _ _ _ _ _ q415 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) (@Eq.refl ℤ (Int.ofNat 11))
   have q418 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104999999999999999998999999999999999999999999999999999996) (Int.ofNat 1)
   have q419 := @Eq.refl ℤ (Int.negSucc 104999999999999999998999999999999999999999999999999999995999999999999999997)
   have q420 := Oom.fuse_both _ _ _ _ _ _ q418 q25 (Int.ofNat 2) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999998999999999999999999999999999999999995999999999999999997) q419
   have q421 := Oom.fuse_cancel _ _ _ _ _ _ q420 q56 (Int.negSucc 104999999999999999998999999999999999999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q422 := Oom.fuse_both _ _ _ _ _ _ q421 Oom.dotU (Int.ofNat 27) (Int.ofNat 0) (Int.ofNat 27) (@Eq.refl ℤ (Int.ofNat 27))
   have q424 := Oom.fuse_both _ _ _ _ _ _ q406 q25 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999998999999999999999999999999999999999998999999999999999998) rfl
   have q425 := Oom.fuse_cancel _ _ _ _ _ _ q424 q56 (Int.negSucc 104999999999999999998999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q426 := Oom.fuse_both _ _ _ _ _ _ q425 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q428 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104999999999999999999999999999999999998999999999999999999) (Int.ofNat 1)
   have q429 := @Eq.refl ℤ (Int.negSucc 104999999999999999999999999999999999998999999999999999998999999999999999998)
   have q430 := Oom.fuse_both _ _ _ _ _ _ q428 q25 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999999999999999999998999999999999999998999999999999999998) q429
   have q431 := Oom.fuse_cancel _ _ _ _ _ _ q430 q56 (Int.negSucc 104999999999999999999999999999999999998999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q432 := Oom.fuse_both _ _ _ _ _ _ q431 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q434 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104999999999999999999999999999999999999999999999999999995) (Int.ofNat 11)
   have q435 := @Eq.refl ℤ (Int.negSucc 104999999999999999999999999999999999999999999999999999994999999999999999998)
   have q436 := Oom.fuse_both _ _ _ _ _ _ q434 q25 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 9545454545454545454545454545454545454545454545454545454090909090909090908) q435
   have q437 := Oom.fuse_cancel _ _ _ _ _ _ q436 q56 (Int.negSucc 104999999999999999999999999999999999999999999999999999994) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q438 := Oom.fuse_both _ _ _ _ _ _ q437 Oom.dotU (Int.ofNat 22) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 22))
   have q443 := fun (q366 : Oom.Miss false q57 → False) (q367 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999999999999999999999999999999999999999) q56 q13)) → Oom.Miss true (Oom.dot
     (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 103999999999999999999999999999999999999999999999999999998) q56 q26)) → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999999999999999999999999999999999999999998) q56 q368)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999999999999999999999999999999999999999998) q56 q26)) → Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999998999999999999999999999999999999999998) q56 q369)) → Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999999999999999999999999999999999999999995) q56 q26)) → Oom.Miss true (Oom.dot (Int.ofNat 27) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999998999999999999999999999999999999999995) q56 q369)) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999998999999999999999999999999999999999998) q56 q26)) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999999999999999999999998999999999999999998) q56 q26)) → Oom.Miss true (Oom.dot (Int.ofNat 22) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999999999999999999999999999999999999994) q56 q26)) → False)
     (q370 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999999999999999999999999999999999999999999999999999999999) q25 q13))) (q371 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot
     (Int.negSucc 103999999999999999999999999999999999999999999999999999998999999999999999998) q25 Oom.dotZ))) (q372 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999999999999999999999999999999999999999998999999999999999998) q25 q13))) (q373 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999999999999999999999999999999999999999998999999999999999998) q25 Oom.dotZ))) (q374 : Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999998999999999999999999999999999999999998999999999999999997) q25 Oom.dotZ))) (q375 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999999999999999999999999999999999999999995999999999999999998) q25 Oom.dotZ))) (q376 : Oom.Miss true (Oom.dot (Int.ofNat 27) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999998999999999999999999999999999999999995999999999999999997) q25 Oom.dotZ))) (q377 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999998999999999999999999999999999999999998999999999999999998) q25 Oom.dotZ))) (q378 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999999999999999999999998999999999999999998999999999999999998) q25 Oom.dotZ))) (q379 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
     (Int.negSucc 9545454545454545454545454545454545454545454545454545454090909090909090908) q25 Oom.dotZ))) => have q441 := (fun (q381 : Oom.Holds false q57) => have q388 := (Oom.fuse_pos _ _ _ _ _ _ q387 rfl rfl rfl true _ q370 q381 :);
     have q394 := (Oom.fuse_pos _ _ _ _ _ _ q393 rfl rfl rfl true _ q371 q381 :); have q401 := (Oom.fuse_pos _ _ _ _ _ _ q400 rfl rfl rfl true _ q372 q381 :); have q405 := (Oom.fuse_pos _ _ _ _ _ _ q404 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q373 q381 :); have q411 := (Oom.fuse_pos _ _ _ _ _ _ q410 rfl rfl rfl true _ q374 q381 :); have q417 := (Oom.fuse_pos _ _ _ _ _ _ q416 rfl rfl rfl true _ q375 q381 :);
     have q423 := (Oom.fuse_pos _ _ _ _ _ _ q422 rfl rfl rfl true _ q376 q381 :); have q427 := (Oom.fuse_pos _ _ _ _ _ _ q426 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q377 q381 :);
     have q433 := (Oom.fuse_pos _ _ _ _ _ _ q432 rfl rfl rfl true _ q378 q381 :); have q439 := (Oom.fuse_pos _ _ _ _ _ _ q438 rfl rfl rfl true _ q379 q381 :); (q367 q388 q394 q401 q405 q411 q417 q423 q427 q433 q439 :) :);
     (Oom.pivot _ _ (fun (q380 : Oom.Miss false q57) => q366 q380) q441 :)
   let q446 := Oom.dot (Int.ofNat 1) q56 q26
   let q447 := Oom.dot (Int.ofNat 1) q56 q368
   let q448 := Oom.dot (Int.ofNat 1) q56 q369
   let q449 := Oom.dot (Int.ofNat 4) q56 q26
   let q450 := Oom.dot (Int.ofNat 4) q56 q369
   let q451 := Oom.dot (Int.ofNat 5) q56 q26
   have q464 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000000000000000000000000000) (Int.ofNat 1)
   have q465 := Oom.fuse_left _ _ _ _ _ _ q464 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q466 := Oom.fuse_right _ _ _ _ _ _ q465 q56 (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999999999999999999999999999999999999999) rfl
   have q467 := Oom.fuse_cancel _ _ _ _ _ _ q466 q86 (Int.negSucc 104999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q468 := Oom.fuse_both _ _ _ _ _ _ q467 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q470 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000) (Int.ofNat 1)
   have q471 := Oom.fuse_left _ _ _ _ _ _ q470 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q472 := Oom.fuse_both _ _ _ _ _ _ q471 q56 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999998) rfl
   have q473 := Oom.fuse_cancel _ _ _ _ _ _ q472 q86 (Int.negSucc 103999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q474 := Oom.fuse_both _ _ _ _ _ _ q473 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) rfl
   have q476 := Oom.fuse_left _ _ _ _ _ _ q465 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q477 := Oom.fuse_both _ _ _ _ _ _ q476 q56 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999999999999999999999999999999999999998) rfl
   have q478 := Oom.fuse_cancel _ _ _ _ _ _ q477 q86 (Int.negSucc 104999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q479 := Oom.fuse_both _ _ _ _ _ _ q478 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q481 := Oom.fuse_left _ _ _ _ _ _ q464 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q482 := Oom.fuse_both _ _ _ _ _ _ q481 q56 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999999999999999999999999999999999999998) rfl
   have q483 := Oom.fuse_cancel _ _ _ _ _ _ q482 q86 (Int.negSucc 104999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q484 := Oom.fuse_both _ _ _ _ _ _ q483 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q486 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104999999999999999999000000000000000000) (Int.ofNat 1)
   have q487 := Oom.fuse_left _ _ _ _ _ _ q486 q25 (Int.ofNat 2) (Int.ofNat 2) rfl
   have q488 := Oom.fuse_both _ _ _ _ _ _ q487 q56 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999998999999999999999999999999999999999998) rfl
   have q489 := Oom.fuse_cancel _ _ _ _ _ _ q488 q86 (Int.negSucc 104999999999999999998999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q490 := Oom.fuse_both _ _ _ _ _ _ q489 Oom.dotU (Int.ofNat 25) (Int.ofNat 0) (Int.ofNat 25) rfl
   have q492 := Oom.fuse_both _ _ _ _ _ _ q481 q56 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999999999999999999999999999999999999995) rfl
   have q493 := Oom.fuse_cancel _ _ _ _ _ _ q492 q86 (Int.negSucc 104999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q494 := Oom.fuse_both _ _ _ _ _ _ q493 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) (@Eq.refl ℤ (Int.ofNat 11))
   have q496 := Oom.fuse_both _ _ _ _ _ _ q487 q56 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999998999999999999999999999999999999999995) rfl
   have q497 := Oom.fuse_cancel _ _ _ _ _ _ q496 q86 (Int.negSucc 104999999999999999998999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q498 := Oom.fuse_both _ _ _ _ _ _ q497 Oom.dotU (Int.ofNat 27) (Int.ofNat 0) (Int.ofNat 27) (@Eq.refl ℤ (Int.ofNat 27))
   have q500 := Oom.fuse_left _ _ _ _ _ _ q486 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q501 := Oom.fuse_both _ _ _ _ _ _ q500 q56 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999998999999999999999999999999999999999998) rfl
   have q502 := Oom.fuse_cancel _ _ _ _ _ _ q501 q86 (Int.negSucc 104999999999999999998999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q503 := Oom.fuse_both _ _ _ _ _ _ q502 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q505 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104999999999999999999999999999999999999) (Int.ofNat 1)
   have q506 := Oom.fuse_left _ _ _ _ _ _ q505 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q507 := Oom.fuse_both _ _ _ _ _ _ q506 q56 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999999999999999999998999999999999999998) rfl
   have q508 := Oom.fuse_cancel _ _ _ _ _ _ q507 q86 (Int.negSucc 104999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q509 := Oom.fuse_both _ _ _ _ _ _ q508 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) rfl
   have q511 := Oom.fuse_both _ _ _ _ _ _ q481 q56 (Int.ofNat 5) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999999999999999999999999999999999999994) rfl
   have q512 := Oom.fuse_cancel _ _ _ _ _ _ q511 q86 (Int.negSucc 104999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q513 := Oom.fuse_both _ _ _ _ _ _ q512 Oom.dotU (Int.ofNat 22) (Int.ofNat 0) (Int.ofNat 22) (@Eq.refl ℤ (Int.ofNat 22))
   have q518 := fun (q444 : Oom.Miss false q87 → False) (q445 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999999999999999999999) q86 q13)) → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU
     (Oom.dot (Int.negSucc 103999999999999999999999999999999999999) q86 q446)) → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999999999999999999999) q86 q447)) → Oom.Miss true (Oom.dot
     (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999999999999999999999) q86 q446)) → Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999998999999999999999999) q86 q448)) → Oom.Miss true
     (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999999999999999999999) q86 q449)) → Oom.Miss true (Oom.dot (Int.ofNat 27) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999998999999999999999999) q86 q450)) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999998999999999999999999) q86 q446)) → Oom.Miss true (Oom.dot
     (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999999999999999999998) q86 q446)) → Oom.Miss true (Oom.dot (Int.ofNat 22) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999999999999999999999) q86 q451)) → False)
     (q452 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999999999999999999999999999999999999999) q56 q13))) (q453 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot
     (Int.negSucc 103999999999999999999999999999999999999999999999999999998) q56 q26))) (q454 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999999999999999999999999999999999999998) q56 q368)))
     (q455 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999999999999999999999999999999999999998) q56 q26))) (q456 : Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999998999999999999999999999999999999999998) q56 q369))) (q457 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999999999999999999999999999999999999995) q56 q26)))
     (q458 : Oom.Miss true (Oom.dot (Int.ofNat 27) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999998999999999999999999999999999999999995) q56 q369))) (q459 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999998999999999999999999999999999999999998) q56 q26))) (q460 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999999999999999999998999999999999999998) q56 q26)))
     (q461 : Oom.Miss true (Oom.dot (Int.ofNat 22) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999999999999999999999999999999999999994) q56 q26))) => have q516 := (fun (q463 : Oom.Holds false q87) =>
     have q469 := (Oom.fuse_pos _ _ _ _ _ _ q468 rfl rfl rfl true _ q452 q463 :); have q475 := (Oom.fuse_pos _ _ _ _ _ _ q474 rfl rfl rfl true _ q453 q463 :); have q480 := (Oom.fuse_pos _ _ _ _ _ _ q479 rfl rfl rfl true _ q454 q463 :);
     have q485 := (Oom.fuse_pos _ _ _ _ _ _ q484 rfl rfl rfl true _ q455 q463 :); have q491 := (Oom.fuse_pos _ _ _ _ _ _ q490 rfl rfl rfl true _ q456 q463 :); have q495 := (Oom.fuse_pos _ _ _ _ _ _ q494 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q457 q463 :); have q499 := (Oom.fuse_pos _ _ _ _ _ _ q498 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q458 q463 :);
     have q504 := (Oom.fuse_pos _ _ _ _ _ _ q503 rfl rfl rfl true _ q459 q463 :); have q510 := (Oom.fuse_pos _ _ _ _ _ _ q509 rfl rfl rfl true _ q460 q463 :); have q514 := (Oom.fuse_pos _ _ _ _ _ _ q513 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q461 q463 :); (q445 q469 q475 q480 q485 q491 q495 q499 q504 q510 q514 :) :); (Oom.pivot _ _ (fun (q462 : Oom.Miss false q87) => q444 q462) q516 :)
   let q521 := Oom.dot (Int.ofNat 1) q86 q446
   have q534 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000000000) (Int.ofNat 1)
   have q535 := Oom.fuse_left _ _ _ _ _ _ q534 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q536 := Oom.fuse_right _ _ _ _ _ _ q535 q86 (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999999999999999999999) rfl
   have q537 := Oom.fuse_cancel _ _ _ _ _ _ q536 q116 (Int.negSucc 104999999999999999999) (Int.ofNat 1) rfl
   have q538 := Oom.fuse_both _ _ _ _ _ _ q537 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q540 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000) (Int.ofNat 1)
   have q541 := Oom.fuse_left _ _ _ _ _ _ q540 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q542 := Oom.fuse_left _ _ _ _ _ _ q541 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q543 := Oom.fuse_right _ _ _ _ _ _ q542 q86 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999) rfl
   have q544 := Oom.fuse_cancel _ _ _ _ _ _ q543 q116 (Int.negSucc 103999999999999999999) (Int.ofNat 1) rfl
   have q545 := Oom.fuse_both _ _ _ _ _ _ q544 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) rfl
   have q547 := Oom.fuse_left _ _ _ _ _ _ q535 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q548 := Oom.fuse_left _ _ _ _ _ _ q547 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q549 := Oom.fuse_right _ _ _ _ _ _ q548 q86 (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999999999999999999999) rfl
   have q550 := Oom.fuse_cancel _ _ _ _ _ _ q549 q116 (Int.negSucc 104999999999999999999) (Int.ofNat 1) rfl
   have q551 := Oom.fuse_both _ _ _ _ _ _ q550 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) rfl
   have q553 := Oom.fuse_left _ _ _ _ _ _ q534 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q554 := Oom.fuse_left _ _ _ _ _ _ q553 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q555 := Oom.fuse_right _ _ _ _ _ _ q554 q86 (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999999999999999999999) rfl
   have q556 := Oom.fuse_cancel _ _ _ _ _ _ q555 q116 (Int.negSucc 104999999999999999999) (Int.ofNat 1) rfl
   have q557 := Oom.fuse_both _ _ _ _ _ _ q556 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) rfl
   have q559 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104999999999999999999) (Int.ofNat 1)
   have q560 := Oom.fuse_left _ _ _ _ _ _ q559 q25 (Int.ofNat 2) (Int.ofNat 2) rfl
   have q561 := Oom.fuse_left _ _ _ _ _ _ q560 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q562 := Oom.fuse_right _ _ _ _ _ _ q561 q86 (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999998999999999999999999) rfl
   have q563 := Oom.fuse_cancel _ _ _ _ _ _ q562 q116 (Int.negSucc 104999999999999999998) (Int.ofNat 1) rfl
   have q564 := Oom.fuse_both _ _ _ _ _ _ q563 Oom.dotU (Int.ofNat 25) (Int.ofNat 0) (Int.ofNat 25) rfl
   have q566 := Oom.fuse_left _ _ _ _ _ _ q553 q56 (Int.ofNat 4) (Int.ofNat 4) rfl
   have q567 := Oom.fuse_right _ _ _ _ _ _ q566 q86 (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999999999999999999999) rfl
   have q568 := Oom.fuse_cancel _ _ _ _ _ _ q567 q116 (Int.negSucc 104999999999999999999) (Int.ofNat 1) rfl
   have q569 := Oom.fuse_both _ _ _ _ _ _ q568 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) (@Eq.refl ℤ (Int.ofNat 11))
   have q571 := Oom.fuse_left _ _ _ _ _ _ q560 q56 (Int.ofNat 4) (Int.ofNat 4) rfl
   have q572 := Oom.fuse_right _ _ _ _ _ _ q571 q86 (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999998999999999999999999) rfl
   have q573 := Oom.fuse_cancel _ _ _ _ _ _ q572 q116 (Int.negSucc 104999999999999999998) (Int.ofNat 1) rfl
   have q574 := Oom.fuse_both _ _ _ _ _ _ q573 Oom.dotU (Int.ofNat 27) (Int.ofNat 0) (Int.ofNat 27) (@Eq.refl ℤ (Int.ofNat 27))
   have q576 := Oom.fuse_left _ _ _ _ _ _ q559 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q577 := Oom.fuse_left _ _ _ _ _ _ q576 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q578 := Oom.fuse_right _ _ _ _ _ _ q577 q86 (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999998999999999999999999) rfl
   have q579 := Oom.fuse_cancel _ _ _ _ _ _ q578 q116 (Int.negSucc 104999999999999999998) (Int.ofNat 1) rfl
   have q580 := Oom.fuse_both _ _ _ _ _ _ q579 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) rfl
   have q582 := Oom.fuse_both _ _ _ _ _ _ q554 q86 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999999999999999999998) rfl
   have q583 := Oom.fuse_cancel _ _ _ _ _ _ q582 q116 (Int.negSucc 104999999999999999999) (Int.ofNat 1) rfl
   have q584 := Oom.fuse_both _ _ _ _ _ _ q583 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q586 := Oom.fuse_left _ _ _ _ _ _ q553 q56 (Int.ofNat 5) (Int.ofNat 5) rfl
   have q587 := Oom.fuse_right _ _ _ _ _ _ q586 q86 (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999999999999999999999) rfl
   have q588 := Oom.fuse_cancel _ _ _ _ _ _ q587 q116 (Int.negSucc 104999999999999999999) (Int.ofNat 1) rfl
   have q589 := Oom.fuse_both _ _ _ _ _ _ q588 Oom.dotU (Int.ofNat 22) (Int.ofNat 0) (Int.ofNat 22) (@Eq.refl ℤ (Int.ofNat 22))
   have q594 := fun (q519 : Oom.Miss false q117 → False) (q520 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999) q116 q13)) → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot
     (Int.negSucc 103999999999999999999) q116 q446)) → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999) q116 q447)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999999) q116 q446)) → Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999998) q116 q448)) → Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999999) q116 q449)) → Oom.Miss true (Oom.dot (Int.ofNat 27) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999998) q116 q450)) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999998) q116 q446)) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999) q116 q521)) → Oom.Miss true (Oom.dot (Int.ofNat 22) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999999) q116 q451)) → False) (q522 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999999999999999999999) q86 q13))) (q523 : Oom.Miss true (Oom.dot
     (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 103999999999999999999999999999999999999) q86 q446))) (q524 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999999999999999999999) q86 q447)))
     (q525 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999999999999999999999) q86 q446))) (q526 : Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999998999999999999999999) q86 q448))) (q527 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999999999999999999999) q86 q449))) (q528 : Oom.Miss true (Oom.dot
     (Int.ofNat 27) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999998999999999999999999) q86 q450))) (q529 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999998999999999999999999) q86 q446)))
     (q530 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999999999999999999998) q86 q446))) (q531 : Oom.Miss true (Oom.dot (Int.ofNat 22) Oom.dotU (Oom.dot
     (Int.negSucc 104999999999999999999999999999999999999) q86 q451))) => have q592 := (fun (q533 : Oom.Holds false q117) => have q539 := (Oom.fuse_pos _ _ _ _ _ _ q538 rfl rfl rfl true _ q522 q533 :);
     have q546 := (Oom.fuse_pos _ _ _ _ _ _ q545 rfl rfl rfl true _ q523 q533 :); have q552 := (Oom.fuse_pos _ _ _ _ _ _ q551 rfl rfl rfl true _ q524 q533 :); have q558 := (Oom.fuse_pos _ _ _ _ _ _ q557 rfl rfl rfl true _ q525 q533 :);
     have q565 := (Oom.fuse_pos _ _ _ _ _ _ q564 rfl rfl rfl true _ q526 q533 :); have q570 := (Oom.fuse_pos _ _ _ _ _ _ q569 rfl rfl rfl true _ q527 q533 :); have q575 := (Oom.fuse_pos _ _ _ _ _ _ q574 rfl rfl rfl true _ q528 q533 :);
     have q581 := (Oom.fuse_pos _ _ _ _ _ _ q580 rfl rfl rfl true _ q529 q533 :); have q585 := (Oom.fuse_pos _ _ _ _ _ _ q584 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q530 q533 :);
     have q590 := (Oom.fuse_pos _ _ _ _ _ _ q589 rfl rfl rfl true _ q531 q533 :); (q520 q539 q546 q552 q558 q565 q570 q575 q581 q585 q590 :) :); (Oom.pivot _ _ (fun (q532 : Oom.Miss false q117) => q519 q532) q592 :)
   let q597 := Oom.dot (Int.negSucc 103) q146 q446
   let q598 := Oom.dot (Int.ofNat 4) Oom.dotU q597
   let q599 := Oom.dot (Int.ofNat 1) q116 q448
   let q600 := Oom.dot (Int.ofNat 1) q116 q450
   let q601 := Oom.dot (Int.ofNat 1) q116 q446
   have q614 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105) (Int.ofNat 1)
   have q615 := Oom.fuse_left _ _ _ _ _ _ q614 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q616 := Oom.fuse_right _ _ _ _ _ _ q615 q116 (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999) rfl
   have q617 := Oom.fuse_cancel _ _ _ _ _ _ q616 q146 (Int.negSucc 104) (Int.ofNat 1) rfl
   have q618 := Oom.fuse_both _ _ _ _ _ _ q617 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q620 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104) (Int.ofNat 1)
   have q621 := Oom.fuse_left _ _ _ _ _ _ q620 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q622 := Oom.fuse_left _ _ _ _ _ _ q621 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q623 := Oom.fuse_right _ _ _ _ _ _ q622 q116 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999) rfl
   have q624 := Oom.fuse_cancel _ _ _ _ _ _ q623 q146 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q625 := Oom.fuse_both _ _ _ _ _ _ q624 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) rfl
   have q627 := Oom.fuse_left _ _ _ _ _ _ q615 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q628 := Oom.fuse_left _ _ _ _ _ _ q627 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q629 := Oom.fuse_right _ _ _ _ _ _ q628 q116 (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999) rfl
   have q630 := Oom.fuse_cancel _ _ _ _ _ _ q629 q146 (Int.negSucc 104) (Int.ofNat 1) rfl
   have q631 := Oom.fuse_both _ _ _ _ _ _ q630 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) rfl
   have q633 := Oom.fuse_left _ _ _ _ _ _ q614 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q634 := Oom.fuse_left _ _ _ _ _ _ q633 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q635 := Oom.fuse_right _ _ _ _ _ _ q634 q116 (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999) rfl
   have q636 := Oom.fuse_cancel _ _ _ _ _ _ q635 q146 (Int.negSucc 104) (Int.ofNat 1) rfl
   have q637 := Oom.fuse_both _ _ _ _ _ _ q636 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) rfl
   have q639 := Oom.fuse_left _ _ _ _ _ _ q614 q25 (Int.ofNat 2) (Int.ofNat 2) rfl
   have q640 := Oom.fuse_left _ _ _ _ _ _ q639 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q641 := Oom.fuse_both _ _ _ _ _ _ q640 q116 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999998) rfl
   have q642 := Oom.fuse_cancel _ _ _ _ _ _ q641 q146 (Int.negSucc 104) (Int.ofNat 1) rfl
   have q643 := Oom.fuse_both _ _ _ _ _ _ q642 Oom.dotU (Int.ofNat 25) (Int.ofNat 0) (Int.ofNat 25) rfl
   have q645 := Oom.fuse_left _ _ _ _ _ _ q633 q56 (Int.ofNat 4) (Int.ofNat 4) rfl
   have q646 := Oom.fuse_right _ _ _ _ _ _ q645 q116 (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999) rfl
   have q647 := Oom.fuse_cancel _ _ _ _ _ _ q646 q146 (Int.negSucc 104) (Int.ofNat 1) rfl
   have q648 := Oom.fuse_both _ _ _ _ _ _ q647 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) (@Eq.refl ℤ (Int.ofNat 11))
   have q650 := Oom.fuse_left _ _ _ _ _ _ q639 q56 (Int.ofNat 4) (Int.ofNat 4) rfl
   have q651 := Oom.fuse_both _ _ _ _ _ _ q650 q116 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999998) rfl
   have q652 := Oom.fuse_cancel _ _ _ _ _ _ q651 q146 (Int.negSucc 104) (Int.ofNat 1) rfl
   have q653 := Oom.fuse_both _ _ _ _ _ _ q652 Oom.dotU (Int.ofNat 27) (Int.ofNat 0) (Int.ofNat 27) (@Eq.refl ℤ (Int.ofNat 27))
   have q655 := Oom.fuse_both _ _ _ _ _ _ q634 q116 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999998) rfl
   have q656 := Oom.fuse_cancel _ _ _ _ _ _ q655 q146 (Int.negSucc 104) (Int.ofNat 1) rfl
   have q657 := Oom.fuse_both _ _ _ _ _ _ q656 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q659 := Oom.fuse_left _ _ _ _ _ _ q634 q86 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q660 := Oom.fuse_right _ _ _ _ _ _ q659 q116 (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999) rfl
   have q661 := Oom.fuse_cancel _ _ _ _ _ _ q660 q146 (Int.negSucc 104) (Int.ofNat 1) rfl
   have q662 := Oom.fuse_both _ _ _ _ _ _ q661 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q664 := Oom.fuse_left _ _ _ _ _ _ q633 q56 (Int.ofNat 5) (Int.ofNat 5) rfl
   have q665 := Oom.fuse_right _ _ _ _ _ _ q664 q116 (Int.negSucc 999999999999999999) (Int.negSucc 104999999999999999999) rfl
   have q666 := Oom.fuse_cancel _ _ _ _ _ _ q665 q146 (Int.negSucc 104) (Int.ofNat 1) rfl
   have q667 := Oom.fuse_both _ _ _ _ _ _ q666 Oom.dotU (Int.ofNat 22) (Int.ofNat 0) (Int.ofNat 22) (@Eq.refl ℤ (Int.ofNat 22))
   have q672 := fun (q595 : Oom.Miss false q147 → False) (q596 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 104) q146 q13)) → Oom.Miss true q598 → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot
     (Int.negSucc 104) q146 q447)) → Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 104) q146 q446)) → Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot (Int.negSucc 104) q146 q599)) → Oom.Miss true (Oom.dot
     (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 104) q146 q449)) → Oom.Miss true (Oom.dot (Int.ofNat 27) Oom.dotU (Oom.dot (Int.negSucc 104) q146 q600)) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot
     (Int.negSucc 104) q146 q601)) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 104) q146 q521)) → Oom.Miss true (Oom.dot (Int.ofNat 22) Oom.dotU (Oom.dot (Int.negSucc 104) q146 q451)) → False)
     (q602 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999) q116 q13))) (q603 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 103999999999999999999) q116 q446)))
     (q604 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999) q116 q447))) (q605 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999) q116 q446)))
     (q606 : Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999998) q116 q448))) (q607 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999) q116 q449)))
     (q608 : Oom.Miss true (Oom.dot (Int.ofNat 27) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999998) q116 q450))) (q609 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999998) q116 q446)))
     (q610 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999) q116 q521))) (q611 : Oom.Miss true (Oom.dot (Int.ofNat 22) Oom.dotU (Oom.dot (Int.negSucc 104999999999999999999) q116 q451))) =>
     have q670 := (fun (q613 : Oom.Holds false q147) => have q619 := (Oom.fuse_pos _ _ _ _ _ _ q618 rfl rfl rfl true _ q602 q613 :); have q626 := (Oom.fuse_pos _ _ _ _ _ _ q625 rfl rfl rfl true _ q603 q613 :);
     have q632 := (Oom.fuse_pos _ _ _ _ _ _ q631 rfl rfl rfl true _ q604 q613 :); have q638 := (Oom.fuse_pos _ _ _ _ _ _ q637 rfl rfl rfl true _ q605 q613 :); have q644 := (Oom.fuse_pos _ _ _ _ _ _ q643 rfl rfl rfl true _ q606 q613 :);
     have q649 := (Oom.fuse_pos _ _ _ _ _ _ q648 rfl rfl rfl true _ q607 q613 :); have q654 := (Oom.fuse_pos _ _ _ _ _ _ q653 rfl rfl rfl true _ q608 q613 :); have q658 := (Oom.fuse_pos _ _ _ _ _ _ q657 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q609 q613 :); have q663 := (Oom.fuse_pos _ _ _ _ _ _ q662 rfl rfl rfl true _ q610 q613 :); have q668 := (Oom.fuse_pos _ _ _ _ _ _ q667 rfl rfl rfl true _ q611 q613 :);
     (q596 q619 q626 q632 q638 q644 q649 q654 q658 q663 q668 :) :); (Oom.pivot _ _ (fun (q612 : Oom.Miss false q147) => q595 q612) q670 :)
   let q674 := Oom.V f.bits
   let q675 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q674 (Oom.dot (Int.negSucc 0) q146 Oom.dotZ))
   let q677 := Oom.dot (Int.negSucc 0) q674 (Oom.dot (Int.negSucc 103) q146 q13)
   let q678 := Oom.dot (Int.negSucc 0) Oom.dotU q677
   have q691 := Oom.fuse_left _ _ _ _ _ _ q50 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q692 := Oom.fuse_both _ _ _ _ _ _ q691 q146 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
   have q693 := Oom.fuse_cancel _ _ _ _ _ _ q692 q674 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q694 := Oom.fuse_both _ _ _ _ _ _ q693 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q696 := Oom.fuse_left _ _ _ _ _ _ q691 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q697 := Oom.fuse_left _ _ _ _ _ _ q696 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q698 := Oom.fuse_both _ _ _ _ _ _ q697 q146 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
   have q699 := Oom.fuse_cancel _ _ _ _ _ _ q698 q674 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q700 := Oom.fuse_both _ _ _ _ _ _ q699 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) rfl
   have q702 := Oom.fuse_left _ _ _ _ _ _ q50 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q703 := Oom.fuse_left _ _ _ _ _ _ q702 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q704 := Oom.fuse_both _ _ _ _ _ _ q703 q146 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
   have q705 := Oom.fuse_cancel _ _ _ _ _ _ q704 q674 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q706 := Oom.fuse_both _ _ _ _ _ _ q705 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) rfl
   have q708 := Oom.fuse_left _ _ _ _ _ _ q50 q25 (Int.ofNat 2) (Int.ofNat 2) rfl
   have q709 := Oom.fuse_left _ _ _ _ _ _ q708 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q710 := Oom.fuse_left _ _ _ _ _ _ q709 q116 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q711 := Oom.fuse_both _ _ _ _ _ _ q710 q146 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
   have q712 := Oom.fuse_cancel _ _ _ _ _ _ q711 q674 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q713 := Oom.fuse_both _ _ _ _ _ _ q712 Oom.dotU (Int.ofNat 25) (Int.ofNat 0) (Int.ofNat 25) rfl
   have q715 := Oom.fuse_left _ _ _ _ _ _ q702 q56 (Int.ofNat 4) (Int.ofNat 4) rfl
   have q716 := Oom.fuse_both _ _ _ _ _ _ q715 q146 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
   have q717 := Oom.fuse_cancel _ _ _ _ _ _ q716 q674 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q718 := Oom.fuse_both _ _ _ _ _ _ q717 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) (@Eq.refl ℤ (Int.ofNat 11))
   have q720 := Oom.fuse_left _ _ _ _ _ _ q708 q56 (Int.ofNat 4) (Int.ofNat 4) rfl
   have q721 := Oom.fuse_left _ _ _ _ _ _ q720 q116 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q722 := Oom.fuse_both _ _ _ _ _ _ q721 q146 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
   have q723 := Oom.fuse_cancel _ _ _ _ _ _ q722 q674 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q724 := Oom.fuse_both _ _ _ _ _ _ q723 Oom.dotU (Int.ofNat 27) (Int.ofNat 0) (Int.ofNat 27) rfl
   have q726 := Oom.fuse_left _ _ _ _ _ _ q703 q116 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q727 := Oom.fuse_both _ _ _ _ _ _ q726 q146 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
   have q728 := Oom.fuse_cancel _ _ _ _ _ _ q727 q674 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q729 := Oom.fuse_both _ _ _ _ _ _ q728 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q731 := Oom.fuse_left _ _ _ _ _ _ q703 q86 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q732 := Oom.fuse_both _ _ _ _ _ _ q731 q146 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
   have q733 := Oom.fuse_cancel _ _ _ _ _ _ q732 q674 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q734 := Oom.fuse_both _ _ _ _ _ _ q733 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q736 := Oom.fuse_left _ _ _ _ _ _ q702 q56 (Int.ofNat 5) (Int.ofNat 5) rfl
   have q737 := Oom.fuse_both _ _ _ _ _ _ q736 q146 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
   have q738 := Oom.fuse_cancel _ _ _ _ _ _ q737 q674 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q739 := Oom.fuse_both _ _ _ _ _ _ q738 Oom.dotU (Int.ofNat 22) (Int.ofNat 0) (Int.ofNat 22) (@Eq.refl ℤ (Int.ofNat 22))
   have q744 := fun (q673 : Oom.Miss false q675 → False) (q676 : Oom.Miss true q678 → Oom.Miss true q598 → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) q674 (Oom.dot (Int.negSucc 103) q146 q447))) → Oom.Miss true
     (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.negSucc 0) q674 q597)) → Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot (Int.negSucc 0) q674 (Oom.dot (Int.negSucc 103) q146 q599))) → Oom.Miss true (Oom.dot
     (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) q674 (Oom.dot (Int.negSucc 103) q146 q449))) → Oom.Miss true (Oom.dot (Int.ofNat 27) Oom.dotU (Oom.dot (Int.negSucc 0) q674 (Oom.dot (Int.negSucc 103) q146 q600))) → Oom.Miss true
     (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q674 (Oom.dot (Int.negSucc 103) q146 q601))) → Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q674 (Oom.dot
     (Int.negSucc 103) q146 q521))) → Oom.Miss true (Oom.dot (Int.ofNat 22) Oom.dotU (Oom.dot (Int.negSucc 0) q674 (Oom.dot (Int.negSucc 103) q146 q451))) → False) (q679 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 104) q146 q13))) (q680 : Oom.Miss true q598) (q681 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 104) q146 q447))) (q682 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot
     (Int.negSucc 104) q146 q446))) (q683 : Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot (Int.negSucc 104) q146 q599))) (q684 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 104) q146 q449)))
     (q685 : Oom.Miss true (Oom.dot (Int.ofNat 27) Oom.dotU (Oom.dot (Int.negSucc 104) q146 q600))) (q686 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 104) q146 q601))) (q687 : Oom.Miss true (Oom.dot
     (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 104) q146 q521))) (q688 : Oom.Miss true (Oom.dot (Int.ofNat 22) Oom.dotU (Oom.dot (Int.negSucc 104) q146 q451))) => have q742 := (fun (q690 : Oom.Holds false q675) =>
     have q695 := (Oom.fuse_pos _ _ _ _ _ _ q694 rfl rfl rfl true _ q679 q690 :); have q701 := (Oom.fuse_pos _ _ _ _ _ _ q700 rfl rfl rfl true _ q681 q690 :); have q707 := (Oom.fuse_pos _ _ _ _ _ _ q706 rfl rfl rfl true _ q682 q690 :);
     have q714 := (Oom.fuse_pos _ _ _ _ _ _ q713 rfl rfl rfl true _ q683 q690 :); have q719 := (Oom.fuse_pos _ _ _ _ _ _ q718 rfl rfl rfl true _ q684 q690 :); have q725 := (Oom.fuse_pos _ _ _ _ _ _ q724 rfl rfl rfl true _ q685 q690 :);
     have q730 := (Oom.fuse_pos _ _ _ _ _ _ q729 rfl rfl rfl true _ q686 q690 :); have q735 := (Oom.fuse_pos _ _ _ _ _ _ q734 rfl rfl rfl true _ q687 q690 :); have q740 := (Oom.fuse_pos _ _ _ _ _ _ q739 rfl rfl rfl true _ q688 q690 :);
     (q676 q695 q680 q701 q707 q714 q719 q725 q730 q735 q740 :) :); (Oom.pivot _ _ (fun (q689 : Oom.Miss false q675) => q673 q689) q742 :)
   let q746 := Oom.L c.s
   let q747 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q746 (Oom.dot (Int.negSucc 0) q146 Oom.dotZ))
   have q752 := Oom.fuse_right _ _ _ _ _ _ q50 q146 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q753 := Oom.fuse_left _ _ _ _ _ _ q752 q674 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q754 := Oom.fuse_cancel _ _ _ _ _ _ q753 q746 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q755 := Oom.fuse_both _ _ _ _ _ _ q754 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q759 := fun (q745 : Oom.Miss false q747 → False) (q748 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q746 (Oom.dot (Int.ofNat 1) q674 Oom.dotZ))) → False) (q749 : Oom.Miss false q675) => have q757 := (fun
     (q751 : Oom.Holds false q747) => have q756 := (Oom.fuse_pos _ _ _ _ _ _ q755 rfl rfl rfl false _ q749 q751 :); (q748 q756 :) :); (Oom.pivot _ _ (fun (q750 : Oom.Miss false q747) => q745 q750) q757 :)
   let q761 := 2 ^ c.S
   have q763 := fun (q760 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q746 (Oom.dot (Int.negSucc 0) (Oom.L q761) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.s_eq c)))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q746 _ _ rfl) q760)
   have q764 := Oom.fuse_right _ _ _ _ _ _ q44 q146 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q765 := Oom.fuse_left _ _ _ _ _ _ q764 (Oom.L q761) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q766 := Oom.fuse_cancel _ _ _ _ _ _ q765 q746 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q767 := Oom.fuse_both _ _ _ _ _ _ q766 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q768 := Oom.fuse_cancel _ _ _ _ _ _ q50 q146 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q769 := Oom.fuse_cancel _ _ _ _ _ _ q768 (Oom.L q761) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q770 := Oom.fuse_both _ _ _ _ _ _ q769 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q771 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q761) (Oom.dot (Int.negSucc 0) q146 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q761))
   have q772 := Oom.fuse_pos _ _ _ _ _ _ q770 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q771
   have q773 := Oom.fuse_neg _ _ _ _ _ _ q767 rfl rfl rfl false false q772
   let q775 := Oom.L f.d
   let q776 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q775 (Oom.dot (Int.negSucc 0) q746 Oom.dotZ))
   have q781 := Oom.fuse_left _ _ _ _ _ _ q50 q674 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q782 := Oom.fuse_right _ _ _ _ _ _ q781 q746 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q783 := Oom.fuse_cancel _ _ _ _ _ _ q782 q775 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q784 := Oom.fuse_both _ _ _ _ _ _ q783 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q788 := fun (q774 : Oom.Miss false q776 → False) (q777 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q775 (Oom.dot (Int.ofNat 1) q674 Oom.dotZ))) → False) (q778 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q746 (Oom.dot (Int.ofNat 1) q674 Oom.dotZ)))) => have q786 := (fun (q780 : Oom.Holds false q776) => have q785 := (Oom.fuse_pos _ _ _ _ _ _ q784 rfl rfl rfl false _ q778 q780 :);
     (q777 q785 :) :); (Oom.pivot _ _ (fun (q779 : Oom.Miss false q776) => q774 q779) q786 :)
   have q791 := fun (q789 : Oom.Miss false q776) => Oom.Laws.L_leRow _ _ (@Focus.d_low c f) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q746 q775 _ _ rfl) q789)
   have q792 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.binary c f))
   have q793 := Oom.fuse_right _ _ _ _ _ _ q44 q674 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q794 := Oom.fuse_left _ _ _ _ _ _ q793 (Oom.L q9) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q795 := Oom.fuse_cancel _ _ _ _ _ _ q794 q775 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q796 := Oom.fuse_both _ _ _ _ _ _ q795 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q797 := Oom.fuse_cancel _ _ _ _ _ _ q50 q674 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q798 := Oom.fuse_cancel _ _ _ _ _ _ q797 (Oom.L q9) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q799 := Oom.fuse_both _ _ _ _ _ _ q798 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q800 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q9) (Oom.dot (Int.ofNat 1) q674 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q9))
   have q801 := Oom.fuse_pos _ _ _ _ _ _ q799 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q800
   have q802 := Oom.fuse_neg _ _ _ _ _ _ q796 rfl rfl rfl false false q801
   have q803 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q775 (Oom.dot (Int.ofNat 1) (Oom.L q9) Oom.dotZ)))) _ q792 q802
   have q804 := Oom.combine _ _ _ q759 (Oom.FM.Forward.lift1 _ _ q763 q773) (Oom.combine _ _ _ q788 q791 q803)
   let q806 := Oom.L c.M
   let q807 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q806 q26)
   let q809 := Oom.dot (Int.ofNat 1) q56 Oom.dotZ
   let q810 := Oom.dot (Int.negSucc 103) q146 q809
   let q811 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q806 q810)
   let q812 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q806 (Oom.dot (Int.negSucc 0) q674 (Oom.dot (Int.negSucc 103) q146 (Oom.dot (Int.ofNat 1) q56 q13))))
   let q813 := Oom.dot (Int.negSucc 0) q674 q810
   let q814 := Oom.dot (Int.ofNat 1) q806 q813
   let q815 := Oom.dot (Int.ofNat 9) Oom.dotU q814
   let q816 := Oom.dot (Int.negSucc 0) q674 (Oom.dot (Int.negSucc 103) q146 (Oom.dot (Int.ofNat 1) q116 q809))
   let q817 := Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot (Int.ofNat 2) q806 q816)
   let q818 := Oom.dot (Int.negSucc 0) q674 (Oom.dot (Int.negSucc 103) q146 (Oom.dot (Int.ofNat 4) q56 Oom.dotZ))
   let q819 := Oom.dot (Int.ofNat 1) q806 q818
   let q820 := Oom.dot (Int.ofNat 11) Oom.dotU q819
   let q821 := Oom.dot (Int.ofNat 27) Oom.dotU (Oom.dot (Int.ofNat 2) q806 (Oom.dot (Int.negSucc 0) q674 (Oom.dot (Int.negSucc 103) q146 (Oom.dot (Int.ofNat 1) q116 (Oom.dot (Int.ofNat 4) q56 Oom.dotZ)))))
   let q822 := Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.ofNat 1) q806 q816)
   let q823 := Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.ofNat 1) q806 (Oom.dot (Int.negSucc 0) q674 (Oom.dot (Int.negSucc 103) q146 (Oom.dot (Int.ofNat 1) q86 q809))))
   let q824 := Oom.dot (Int.ofNat 22) Oom.dotU (Oom.dot (Int.ofNat 1) q806 (Oom.dot (Int.negSucc 0) q674 (Oom.dot (Int.negSucc 103) q146 (Oom.dot (Int.ofNat 5) q56 Oom.dotZ))))
   have q837 := Oom.fuse_right _ _ _ _ _ _ q50 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q838 := Oom.fuse_left _ _ _ _ _ _ q837 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q839 := Oom.fuse_left _ _ _ _ _ _ q838 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q840 := Oom.fuse_cancel _ _ _ _ _ _ q839 q806 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q841 := Oom.fuse_both _ _ _ _ _ _ q840 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) rfl
   have q843 := Oom.fuse_right _ _ _ _ _ _ q691 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q844 := Oom.fuse_left _ _ _ _ _ _ q843 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q845 := Oom.fuse_left _ _ _ _ _ _ q844 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q846 := Oom.fuse_left _ _ _ _ _ _ q845 q674 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q847 := Oom.fuse_cancel _ _ _ _ _ _ q846 q806 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q848 := Oom.fuse_both _ _ _ _ _ _ q847 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) rfl
   have q850 := Oom.fuse_left _ _ _ _ _ _ q839 q674 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q851 := Oom.fuse_cancel _ _ _ _ _ _ q850 q806 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q852 := Oom.fuse_both _ _ _ _ _ _ q851 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q854 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
   have q855 := Oom.fuse_right _ _ _ _ _ _ q854 q25 (Int.ofNat 1) (Int.ofNat 2) rfl
   have q856 := Oom.fuse_left _ _ _ _ _ _ q855 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q857 := Oom.fuse_left _ _ _ _ _ _ q856 q116 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q858 := Oom.fuse_left _ _ _ _ _ _ q857 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q859 := Oom.fuse_left _ _ _ _ _ _ q858 q674 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q860 := Oom.fuse_cancel _ _ _ _ _ _ q859 q806 (Int.ofNat 2) (Int.negSucc 0) rfl
   have q861 := Oom.fuse_both _ _ _ _ _ _ q860 Oom.dotU (Int.ofNat 25) (Int.ofNat 0) (Int.ofNat 25) rfl
   have q863 := Oom.fuse_left _ _ _ _ _ _ q837 q56 (Int.ofNat 4) (Int.ofNat 4) rfl
   have q864 := Oom.fuse_left _ _ _ _ _ _ q863 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q865 := Oom.fuse_left _ _ _ _ _ _ q864 q674 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q866 := Oom.fuse_cancel _ _ _ _ _ _ q865 q806 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q867 := Oom.fuse_both _ _ _ _ _ _ q866 Oom.dotU (Int.ofNat 11) (Int.ofNat 0) (Int.ofNat 11) rfl
   have q869 := Oom.fuse_left _ _ _ _ _ _ q855 q56 (Int.ofNat 4) (Int.ofNat 4) rfl
   have q870 := Oom.fuse_left _ _ _ _ _ _ q869 q116 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q871 := Oom.fuse_left _ _ _ _ _ _ q870 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q872 := Oom.fuse_left _ _ _ _ _ _ q871 q674 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q873 := Oom.fuse_cancel _ _ _ _ _ _ q872 q806 (Int.ofNat 2) (Int.negSucc 0) rfl
   have q874 := Oom.fuse_both _ _ _ _ _ _ q873 Oom.dotU (Int.ofNat 27) (Int.ofNat 0) (Int.ofNat 27) rfl
   have q876 := Oom.fuse_left _ _ _ _ _ _ q838 q116 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q877 := Oom.fuse_left _ _ _ _ _ _ q876 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q878 := Oom.fuse_left _ _ _ _ _ _ q877 q674 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q879 := Oom.fuse_cancel _ _ _ _ _ _ q878 q806 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q880 := Oom.fuse_both _ _ _ _ _ _ q879 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) rfl
   have q882 := Oom.fuse_left _ _ _ _ _ _ q838 q86 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q883 := Oom.fuse_left _ _ _ _ _ _ q882 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q884 := Oom.fuse_left _ _ _ _ _ _ q883 q674 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q885 := Oom.fuse_cancel _ _ _ _ _ _ q884 q806 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q886 := Oom.fuse_both _ _ _ _ _ _ q885 Oom.dotU (Int.ofNat 20) (Int.ofNat 0) (Int.ofNat 20) rfl
   have q888 := Oom.fuse_left _ _ _ _ _ _ q837 q56 (Int.ofNat 5) (Int.ofNat 5) rfl
   have q889 := Oom.fuse_left _ _ _ _ _ _ q888 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q890 := Oom.fuse_left _ _ _ _ _ _ q889 q674 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q891 := Oom.fuse_cancel _ _ _ _ _ _ q890 q806 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q892 := Oom.fuse_both _ _ _ _ _ _ q891 Oom.dotU (Int.ofNat 22) (Int.ofNat 0) (Int.ofNat 22) rfl
   have q897 := fun (q805 : Oom.Miss false q807 → False)
     (q808 : Oom.Miss true q678 → Oom.Miss true q811 → Oom.Miss true q812 → Oom.Miss true q815 → Oom.Miss true q817 → Oom.Miss true q820 → Oom.Miss true q821 → Oom.Miss true q822 → Oom.Miss true q823 → Oom.Miss true q824 → False)
     (q825 : Oom.Miss true q678) (q826 : Oom.Miss true q598) (q827 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) q674 (Oom.dot (Int.negSucc 103) q146 q447)))) (q828 : Oom.Miss true (Oom.dot (Int.ofNat 9) Oom.dotU
     (Oom.dot (Int.negSucc 0) q674 q597))) (q829 : Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot (Int.negSucc 0) q674 (Oom.dot (Int.negSucc 103) q146 q599)))) (q830 : Oom.Miss true (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot
     (Int.negSucc 0) q674 (Oom.dot (Int.negSucc 103) q146 q449)))) (q831 : Oom.Miss true (Oom.dot (Int.ofNat 27) Oom.dotU (Oom.dot (Int.negSucc 0) q674 (Oom.dot (Int.negSucc 103) q146 q600)))) (q832 : Oom.Miss true (Oom.dot
     (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q674 (Oom.dot (Int.negSucc 103) q146 q601)))) (q833 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.negSucc 0) q674 (Oom.dot (Int.negSucc 103) q146 q521))))
     (q834 : Oom.Miss true (Oom.dot (Int.ofNat 22) Oom.dotU (Oom.dot (Int.negSucc 0) q674 (Oom.dot (Int.negSucc 103) q146 q451)))) => have q895 := (fun (q836 : Oom.Holds false q807) =>
     have q842 := (Oom.fuse_pos _ _ _ _ _ _ q841 rfl rfl rfl true _ q826 q836 :); have q849 := (Oom.fuse_pos _ _ _ _ _ _ q848 rfl rfl rfl true _ q827 q836 :); have q853 := (Oom.fuse_pos _ _ _ _ _ _ q852 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q828 q836 :); have q862 := (Oom.fuse_pos _ _ _ _ _ _ q861 rfl rfl rfl true _ q829 q836 :); have q868 := (Oom.fuse_pos _ _ _ _ _ _ q867 rfl rfl rfl true _ q830 q836 :);
     have q875 := (Oom.fuse_pos _ _ _ _ _ _ q874 rfl rfl rfl true _ q831 q836 :); have q881 := (Oom.fuse_pos _ _ _ _ _ _ q880 rfl rfl rfl true _ q832 q836 :); have q887 := (Oom.fuse_pos _ _ _ _ _ _ q886 rfl rfl rfl true _ q833 q836 :);
     have q893 := (Oom.fuse_pos _ _ _ _ _ _ q892 rfl rfl rfl true _ q834 q836 :); (q808 q825 q842 q849 q853 q862 q868 q875 q881 q887 q893 :) :); (Oom.pivot _ _ (fun (q835 : Oom.Miss false q807) => q805 q835) q895 :)
   have q898 := Oom.fuse_right _ _ _ _ _ _ q44 q25 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q899 := Oom.fuse_left _ _ _ _ _ _ q898 (Oom.L (2 ^ c.M)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q900 := Oom.fuse_cancel _ _ _ _ _ _ q899 q806 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q901 := Oom.fuse_both _ _ _ _ _ _ q900 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q902 := Oom.fuse_cancel _ _ _ _ _ _ q50 q25 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q903 := Oom.fuse_cancel _ _ _ _ _ _ q902 (Oom.L (2 ^ c.M)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q904 := Oom.fuse_both _ _ _ _ _ _ q903 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q905 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.M)) q26)) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M)))
   have q906 := Oom.fuse_pos _ _ _ _ _ _ q904 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q905
   have q907 := Oom.fuse_neg _ _ _ _ _ _ q901 rfl rfl rfl false false q906
   have q908 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q806 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.M)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Scale.M_upper c)) q907
   let q910 := Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) q806 Oom.dotZ)
   let q912 := Oom.dot (Int.negSucc 0) q806 Oom.dotZ
   let q913 := Oom.dot (Int.negSucc 6) Oom.dotU q912
   have q926 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 66)
   have q927 := Oom.fuse_cancel _ _ _ _ _ _ q926 q806 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q928 := Oom.fuse_both _ _ _ _ _ _ q927 Oom.dotU (Int.negSucc 6) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q933 := fun (q909 : Oom.Miss false q910 → False)
     (q911 : Oom.Miss true q913 → Oom.Miss true q678 → Oom.Miss true q811 → Oom.Miss true q812 → Oom.Miss true q815 → Oom.Miss true q817 → Oom.Miss true q820 → Oom.Miss true q821 → Oom.Miss true q822 → Oom.Miss true q823 → Oom.Miss true q824 → False)
     (q914 : Oom.Miss true q678) (q915 : Oom.Miss true q811) (q916 : Oom.Miss true q812) (q917 : Oom.Miss true q815) (q918 : Oom.Miss true q817) (q919 : Oom.Miss true q820) (q920 : Oom.Miss true q821) (q921 : Oom.Miss true q822)
     (q922 : Oom.Miss true q823) (q923 : Oom.Miss true q824) => have q931 := (fun (q925 : Oom.Holds false q910) => have q929 := (Oom.fuse_pos _ _ _ _ _ _ q928 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q925 :);
     (q911 q929 q914 q915 q916 q917 q918 q919 q920 q921 q922 q923 :) :); (Oom.pivot _ _ (fun (q924 : Oom.Miss false q910) => q909 q924) q931 :)
   have q936 := fun (q934 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q806 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.M_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q806 _ _ rfl) q934)
   have q937 := Oom.fuse_left _ _ _ _ _ _ q44 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q938 := Oom.fuse_cancel _ _ _ _ _ _ q937 q806 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q939 := Oom.fuse_both _ _ _ _ _ _ q938 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
   have q940 := Oom.fuse_cancel _ _ _ _ _ _ q50 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q941 := Oom.fuse_both _ _ _ _ _ _ q940 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
   have q942 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
   have q943 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) q942
   have q944 := Oom.fuse_pos _ _ _ _ _ _ q941 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q943
   have q945 := Oom.fuse_neg _ _ _ _ _ _ q939 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q944
   let q947 := Oom.L c.R0
   let q948 := Oom.dot (Int.ofNat 22) Oom.dotU (Oom.dot (Int.ofNat 1) q947 q819)
   have q965 := Oom.fuse_both _ _ _ _ _ _ q50 q56 (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) rfl
   have q966 := Oom.fuse_right _ _ _ _ _ _ q965 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q967 := Oom.fuse_right _ _ _ _ _ _ q966 q674 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q968 := Oom.fuse_right _ _ _ _ _ _ q967 q806 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q969 := Oom.fuse_cancel _ _ _ _ _ _ q968 q947 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q970 := Oom.fuse_both _ _ _ _ _ _ q969 Oom.dotU (Int.ofNat 0) (Int.ofNat 22) (Int.ofNat 22) rfl
   have q973 := fun (q946 : Oom.Miss true q913 → Oom.Miss true q678 → Oom.Miss true q811 → Oom.Miss true q812 → Oom.Miss true q815 → Oom.Miss true q817 → Oom.Miss true q820 → Oom.Miss true q821 → Oom.Miss true q948 → Oom.Miss true q822 → Oom.Miss true q823 → False)
     (q949 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q947 q809)) → False) (q950 : Oom.Miss true q913) (q951 : Oom.Miss true q678) (q952 : Oom.Miss true q811) (q953 : Oom.Miss true q812)
     (q954 : Oom.Miss true q815) (q955 : Oom.Miss true q817) (q956 : Oom.Miss true q820) (q957 : Oom.Miss true q821) (q958 : Oom.Miss true q822) (q959 : Oom.Miss true q823) (q960 : Oom.Miss true q824) => have q963 := (fun
     (q961 : Oom.Miss true q948) => q946 q950 q951 q952 q953 q954 q955 q956 q957 q961 q958 q959 :); have q972 := (fun (q964 : Oom.Holds true q948) => have q971 := (Oom.fuse_pos _ _ _ _ _ _ q970 rfl rfl rfl false _ q960 q964 :);
     (q949 q971 :) :); (Oom.pivot _ _ q963 q972 :)
   let q975 := Oom.L c.R
   let q976 := Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.ofNat 1) q975 q814)
   have q993 := Oom.fuse_right _ _ _ _ _ _ q50 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q994 := Oom.fuse_left _ _ _ _ _ _ q993 q86 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q995 := Oom.fuse_right _ _ _ _ _ _ q994 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q996 := Oom.fuse_right _ _ _ _ _ _ q995 q674 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q997 := Oom.fuse_right _ _ _ _ _ _ q996 q806 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q998 := Oom.fuse_cancel _ _ _ _ _ _ q997 q975 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q999 := Oom.fuse_both _ _ _ _ _ _ q998 Oom.dotU (Int.ofNat 0) (Int.ofNat 20) (Int.ofNat 20) rfl
   have q1002 := fun (q974 : Oom.Miss true q913 → Oom.Miss true q678 → Oom.Miss true q811 → Oom.Miss true q812 → Oom.Miss true q815 → Oom.Miss true q817 → Oom.Miss true q976 → Oom.Miss true q820 → Oom.Miss true q821 → Oom.Miss true q948 → Oom.Miss true q822 → False)
     (q977 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q975 (Oom.dot (Int.ofNat 1) q86 Oom.dotZ))) → False) (q978 : Oom.Miss true q913) (q979 : Oom.Miss true q678) (q980 : Oom.Miss true q811)
     (q981 : Oom.Miss true q812) (q982 : Oom.Miss true q815) (q983 : Oom.Miss true q817) (q984 : Oom.Miss true q820) (q985 : Oom.Miss true q821) (q986 : Oom.Miss true q948) (q987 : Oom.Miss true q822) (q988 : Oom.Miss true q823) =>
     have q991 := (fun (q989 : Oom.Miss true q976) => q974 q978 q979 q980 q981 q982 q983 q989 q984 q985 q986 q987 :); have q1001 := (fun (q992 : Oom.Holds true q976) =>
     have q1000 := (Oom.fuse_pos _ _ _ _ _ _ q999 rfl rfl rfl false _ q988 q992 :); (q977 q1000 :) :); (Oom.pivot _ _ q991 q1001 :)
   let q1004 := Oom.L c.dS
   let q1005 := Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.ofNat 1) q1004 q814)
   have q1022 := Oom.fuse_left _ _ _ _ _ _ q993 q116 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1023 := Oom.fuse_right _ _ _ _ _ _ q1022 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1024 := Oom.fuse_right _ _ _ _ _ _ q1023 q674 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1025 := Oom.fuse_right _ _ _ _ _ _ q1024 q806 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1026 := Oom.fuse_cancel _ _ _ _ _ _ q1025 q1004 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1027 := Oom.fuse_both _ _ _ _ _ _ q1026 Oom.dotU (Int.ofNat 0) (Int.ofNat 20) (Int.ofNat 20) rfl
   have q1030 := fun (q1003 : Oom.Miss true q913 → Oom.Miss true q678 → Oom.Miss true q811 → Oom.Miss true q812 → Oom.Miss true q815 → Oom.Miss true q817 → Oom.Miss true q1005 → Oom.Miss true q976 → Oom.Miss true q820 → Oom.Miss true q821 → Oom.Miss true q948 → False)
     (q1006 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1004 (Oom.dot (Int.ofNat 1) q116 Oom.dotZ))) → False) (q1007 : Oom.Miss true q913) (q1008 : Oom.Miss true q678) (q1009 : Oom.Miss true q811)
     (q1010 : Oom.Miss true q812) (q1011 : Oom.Miss true q815) (q1012 : Oom.Miss true q817) (q1013 : Oom.Miss true q976) (q1014 : Oom.Miss true q820) (q1015 : Oom.Miss true q821) (q1016 : Oom.Miss true q948) (q1017 : Oom.Miss true q822) =>
     have q1020 := (fun (q1018 : Oom.Miss true q1005) => q1003 q1007 q1008 q1009 q1010 q1011 q1012 q1018 q1013 q1014 q1015 q1016 :); have q1029 := (fun (q1021 : Oom.Holds true q1005) =>
     have q1028 := (Oom.fuse_pos _ _ _ _ _ _ q1027 rfl rfl rfl false _ q1017 q1021 :); (q1006 q1028 :) :); (Oom.pivot _ _ q1020 q1029 :)
   let q1032 := Oom.L c.S
   let q1033 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1032 (Oom.dot (Int.ofNat 1) q116 Oom.dotZ))
   have q1049 := Oom.fuse_left _ _ _ _ _ _ q50 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1050 := Oom.fuse_right _ _ _ _ _ _ q1049 q116 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1051 := Oom.fuse_left _ _ _ _ _ _ q1050 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1052 := Oom.fuse_left _ _ _ _ _ _ q1051 q674 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1053 := Oom.fuse_left _ _ _ _ _ _ q1052 q806 (Int.ofNat 2) (Int.ofNat 2) rfl
   have q1054 := Oom.fuse_cancel _ _ _ _ _ _ q1053 q1032 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1055 := Oom.fuse_both _ _ _ _ _ _ q1054 Oom.dotU (Int.ofNat 25) (Int.ofNat 0) (Int.ofNat 25) rfl
   have q1057 := Oom.fuse_left _ _ _ _ _ _ q50 q56 (Int.ofNat 4) (Int.ofNat 4) rfl
   have q1058 := Oom.fuse_right _ _ _ _ _ _ q1057 q116 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1059 := Oom.fuse_left _ _ _ _ _ _ q1058 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1060 := Oom.fuse_left _ _ _ _ _ _ q1059 q674 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1061 := Oom.fuse_left _ _ _ _ _ _ q1060 q806 (Int.ofNat 2) (Int.ofNat 2) rfl
   have q1062 := Oom.fuse_cancel _ _ _ _ _ _ q1061 q1032 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1063 := Oom.fuse_both _ _ _ _ _ _ q1062 Oom.dotU (Int.ofNat 27) (Int.ofNat 0) (Int.ofNat 27) rfl
   have q1067 := fun (q1031 : Oom.Miss false q1033 → False) (q1034 : Oom.Miss true q913 → Oom.Miss true q678 → Oom.Miss true q811 → Oom.Miss true q812 → Oom.Miss true q815 → Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot
     (Int.ofNat 1) q1032 (Oom.dot (Int.ofNat 2) q806 q813))) → Oom.Miss true q1005 → Oom.Miss true q976 → Oom.Miss true q820 → Oom.Miss true (Oom.dot (Int.ofNat 27) Oom.dotU (Oom.dot (Int.ofNat 1) q1032 (Oom.dot
     (Int.ofNat 2) q806 q818))) → Oom.Miss true q948 → False) (q1035 : Oom.Miss true q913) (q1036 : Oom.Miss true q678) (q1037 : Oom.Miss true q811) (q1038 : Oom.Miss true q812) (q1039 : Oom.Miss true q815) (q1040 : Oom.Miss true q817)
     (q1041 : Oom.Miss true q1005) (q1042 : Oom.Miss true q976) (q1043 : Oom.Miss true q820) (q1044 : Oom.Miss true q821) (q1045 : Oom.Miss true q948) => have q1047 := (fun (q1046 : Oom.Miss false q1033) => q1031 q1046 :);
     have q1066 := (fun (q1048 : Oom.Holds false q1033) => have q1056 := (Oom.fuse_pos _ _ _ _ _ _ q1055 rfl rfl rfl true _ q1040 q1048 :); have q1064 := (Oom.fuse_pos _ _ _ _ _ _ q1063 rfl rfl rfl true _ q1044 q1048 :);
     (q1034 q1035 q1036 q1037 q1038 q1039 q1056 q1041 q1042 q1043 q1064 q1045 :) :); (Oom.pivot _ _ q1047 q1066 :)
   have q1068 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.S_eq c))
   have q1069 := Oom.fuse_right _ _ _ _ _ _ q44 q116 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1070 := Oom.fuse_left _ _ _ _ _ _ q1069 (Oom.L (2 ^ c.dS)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1071 := Oom.fuse_cancel _ _ _ _ _ _ q1070 q1032 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1072 := Oom.fuse_both _ _ _ _ _ _ q1071 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1073 := Oom.fuse_cancel _ _ _ _ _ _ q50 q116 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1074 := Oom.fuse_cancel _ _ _ _ _ _ q1073 (Oom.L (2 ^ c.dS)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1075 := Oom.fuse_both _ _ _ _ _ _ q1074 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1076 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dS)) (Oom.dot (Int.ofNat 1) q116 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dS)))
   have q1077 := Oom.fuse_pos _ _ _ _ _ _ q1075 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1076
   have q1078 := Oom.fuse_neg _ _ _ _ _ _ q1072 rfl rfl rfl false false q1077
   let q1079 := Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dS)) Oom.dotZ
   have q1080 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1032 q1079))) _ q1068 q1078
   let q1082 := Oom.L q2
   let q1083 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q1082 (Oom.dot (Int.ofNat 1) q806 q809))
   let q1085 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1082 (Oom.dot (Int.negSucc 103) q146 Oom.dotZ))
   let q1086 := Oom.dot (Int.ofNat 1) q1082 q677
   let q1087 := Oom.dot (Int.ofNat 1) Oom.dotU q1086
   let q1088 := Oom.dot (Int.negSucc 0) q674 (Oom.dot (Int.negSucc 103) q146 Oom.dotZ)
   let q1089 := Oom.dot (Int.negSucc 0) q674 (Oom.dot (Int.negSucc 103) q146 (Oom.dot (Int.ofNat 3) q56 Oom.dotZ))
   have q1104 := Oom.fuse_left _ _ _ _ _ _ q993 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1105 := Oom.fuse_right _ _ _ _ _ _ q1104 q806 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1106 := Oom.fuse_cancel _ _ _ _ _ _ q1105 q1082 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1107 := Oom.fuse_both _ _ _ _ _ _ q1106 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q1109 := Oom.fuse_right _ _ _ _ _ _ q691 q56 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1110 := Oom.fuse_left _ _ _ _ _ _ q1109 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1111 := Oom.fuse_left _ _ _ _ _ _ q1110 q674 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1112 := Oom.fuse_right _ _ _ _ _ _ q1111 q806 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1113 := Oom.fuse_cancel _ _ _ _ _ _ q1112 q1082 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1114 := Oom.fuse_both _ _ _ _ _ _ q1113 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) rfl
   have q1116 := Oom.fuse_left _ _ _ _ _ _ q1104 q674 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1117 := Oom.fuse_right _ _ _ _ _ _ q1116 q806 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1118 := Oom.fuse_cancel _ _ _ _ _ _ q1117 q1082 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1119 := Oom.fuse_both _ _ _ _ _ _ q1118 Oom.dotU (Int.ofNat 6) (Int.ofNat 3) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q1121 := Oom.fuse_both _ _ _ _ _ _ q1116 q806 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q1122 := Oom.fuse_left _ _ _ _ _ _ q1121 q1032 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1123 := Oom.fuse_cancel _ _ _ _ _ _ q1122 q1082 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1124 := Oom.fuse_both _ _ _ _ _ _ q1123 Oom.dotU (Int.ofNat 22) (Int.ofNat 3) (Int.ofNat 25) (@Eq.refl ℤ (Int.ofNat 25))
   have q1126 := Oom.fuse_left _ _ _ _ _ _ q1117 q1004 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1127 := Oom.fuse_cancel _ _ _ _ _ _ q1126 q1082 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1128 := Oom.fuse_both _ _ _ _ _ _ q1127 Oom.dotU (Int.ofNat 17) (Int.ofNat 3) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q1130 := Oom.fuse_left _ _ _ _ _ _ q1117 q975 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1131 := Oom.fuse_cancel _ _ _ _ _ _ q1130 q1082 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1132 := Oom.fuse_both _ _ _ _ _ _ q1131 Oom.dotU (Int.ofNat 17) (Int.ofNat 3) (Int.ofNat 20) (@Eq.refl ℤ (Int.ofNat 20))
   have q1134 := Oom.fuse_both _ _ _ _ _ _ q50 q56 (Int.ofNat 3) (Int.ofNat 1) (Int.ofNat 4) rfl
   have q1135 := Oom.fuse_left _ _ _ _ _ _ q1134 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1136 := Oom.fuse_left _ _ _ _ _ _ q1135 q674 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1137 := Oom.fuse_right _ _ _ _ _ _ q1136 q806 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1138 := Oom.fuse_cancel _ _ _ _ _ _ q1137 q1082 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1139 := Oom.fuse_both _ _ _ _ _ _ q1138 Oom.dotU (Int.ofNat 8) (Int.ofNat 3) (Int.ofNat 11) rfl
   have q1141 := Oom.fuse_both _ _ _ _ _ _ q1136 q806 (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
   have q1142 := Oom.fuse_left _ _ _ _ _ _ q1141 q1032 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1143 := Oom.fuse_cancel _ _ _ _ _ _ q1142 q1082 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1144 := Oom.fuse_both _ _ _ _ _ _ q1143 Oom.dotU (Int.ofNat 24) (Int.ofNat 3) (Int.ofNat 27) (@Eq.refl ℤ (Int.ofNat 27))
   have q1146 := Oom.fuse_left _ _ _ _ _ _ q1137 q947 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1147 := Oom.fuse_cancel _ _ _ _ _ _ q1146 q1082 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1148 := Oom.fuse_both _ _ _ _ _ _ q1147 Oom.dotU (Int.ofNat 19) (Int.ofNat 3) (Int.ofNat 22) (@Eq.refl ℤ (Int.ofNat 22))
   have q1152 := fun (q1081 : Oom.Miss false q1083 → False) (q1084 : Oom.Miss true q913 → Oom.Miss true q678 → Oom.Miss true q1085 → Oom.Miss true q1087 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot
     (Int.ofNat 1) q1082 q1088)) → Oom.Miss true (Oom.dot (Int.ofNat 22) Oom.dotU (Oom.dot (Int.ofNat 1) q1082 (Oom.dot (Int.ofNat 1) q1032 (Oom.dot (Int.ofNat 1) q806 q1088)))) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot
     (Int.ofNat 1) q1082 (Oom.dot (Int.ofNat 1) q1004 q1088))) → Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.ofNat 1) q1082 (Oom.dot (Int.ofNat 1) q975 q1088))) → Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot
     (Int.ofNat 1) q1082 q1089)) → Oom.Miss true (Oom.dot (Int.ofNat 24) Oom.dotU (Oom.dot (Int.ofNat 1) q1082 (Oom.dot (Int.ofNat 1) q1032 (Oom.dot (Int.ofNat 1) q806 q1089)))) → Oom.Miss true (Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot
     (Int.ofNat 1) q1082 (Oom.dot (Int.ofNat 1) q947 q1089))) → False) (q1090 : Oom.Miss true q913) (q1091 : Oom.Miss true q678) (q1092 : Oom.Miss true q811) (q1093 : Oom.Miss true q812) (q1094 : Oom.Miss true q815) (q1095 : Oom.Miss true
     (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot (Int.ofNat 1) q1032 (Oom.dot (Int.ofNat 2) q806 q813)))) (q1096 : Oom.Miss true q1005) (q1097 : Oom.Miss true q976) (q1098 : Oom.Miss true q820) (q1099 : Oom.Miss true (Oom.dot
     (Int.ofNat 27) Oom.dotU (Oom.dot (Int.ofNat 1) q1032 (Oom.dot (Int.ofNat 2) q806 q818)))) (q1100 : Oom.Miss true q948) => have q1102 := (fun (q1101 : Oom.Miss false q1083) => q1081 q1101 :); have q1151 := (fun
     (q1103 : Oom.Holds false q1083) => have q1108 := (Oom.fuse_pos _ _ _ _ _ _ q1107 rfl rfl rfl true _ q1092 q1103 :); have q1115 := (Oom.fuse_pos _ _ _ _ _ _ q1114 rfl rfl rfl true _ q1093 q1103 :);
     have q1120 := (Oom.fuse_pos _ _ _ _ _ _ q1119 rfl rfl rfl true _ q1094 q1103 :); have q1125 := (Oom.fuse_pos _ _ _ _ _ _ q1124 rfl rfl rfl true _ q1095 q1103 :); have q1129 := (Oom.fuse_pos _ _ _ _ _ _ q1128 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1096 q1103 :); have q1133 := (Oom.fuse_pos _ _ _ _ _ _ q1132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1097 q1103 :);
     have q1140 := (Oom.fuse_pos _ _ _ _ _ _ q1139 rfl rfl rfl true _ q1098 q1103 :); have q1145 := (Oom.fuse_pos _ _ _ _ _ _ q1144 rfl rfl rfl true _ q1099 q1103 :); have q1149 := (Oom.fuse_pos _ _ _ _ _ _ q1148 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1100 q1103 :); (q1084 q1090 q1091 q1108 q1115 q1120 q1125 q1129 q1133 q1140 q1145 q1149 :) :); (Oom.pivot _ _ q1102 q1151 :)
   let q1154 := Oom.L (layout g).M
   let q1155 := Oom.L (8 * c.k)
   have q1158 := fun (q1153 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1082 (Oom.dot (Int.ofNat 1) q1154 (Oom.dot (Int.ofNat 1) q1155 Oom.dotZ))))) (q1156 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1082 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q2)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1082 _ _ _ (@Oom.Order.step _ _ q1155 q1154 _ _ rfl) rfl) q1153) q1156
   have q1159 := Oom.fuse_right _ _ _ _ _ _ q44 q56 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1160 := Oom.fuse_right _ _ _ _ _ _ q1159 q806 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1161 := Oom.fuse_left _ _ _ _ _ _ q1160 q1155 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1162 := Oom.fuse_left _ _ _ _ _ _ q1161 q1154 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1163 := Oom.fuse_cancel _ _ _ _ _ _ q1162 q1082 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1164 := Oom.fuse_both _ _ _ _ _ _ q1163 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) rfl
   have q1165 := Oom.fuse_cancel _ _ _ _ _ _ q50 q56 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1166 := Oom.fuse_left _ _ _ _ _ _ q1165 q806 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1167 := Oom.fuse_left _ _ _ _ _ _ q1166 q1155 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1168 := Oom.fuse_cancel _ _ _ _ _ _ q1167 q1154 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1169 := Oom.fuse_both _ _ _ _ _ _ q1168 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
   have q1172 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (8 * c.k))
   have q1174 := fun (q1170 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1155 (Oom.dot (Int.ofNat 1) (Oom.L c.k) (Oom.dot (Int.ofNat 1) (Oom.L 8) Oom.dotZ))))) (q1171 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1155 Oom.dotZ))) => And.left q1172 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1155 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1170) q1171
   have q1175 := Oom.fuse_right _ _ _ _ _ _ q44 q806 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1176 := Oom.fuse_left _ _ _ _ _ _ q1175 (Oom.L 8) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1177 := Oom.fuse_left _ _ _ _ _ _ q1176 (Oom.L c.k) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1178 := Oom.fuse_cancel _ _ _ _ _ _ q1177 q1155 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1179 := Oom.fuse_both _ _ _ _ _ _ q1178 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) rfl
   have q1180 := Oom.fuse_cancel _ _ _ _ _ _ q50 q806 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1181 := Oom.fuse_left _ _ _ _ _ _ q1180 (Oom.L 8) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1182 := Oom.fuse_cancel _ _ _ _ _ _ q1181 (Oom.L c.k) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1183 := Oom.fuse_both _ _ _ _ _ _ q1182 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q1184 := Oom.fuse_pos _ _ _ _ _ _ q1183 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q50 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 8 rfl 3 (@Eq.refl Bool true)))) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_leRow _ _
     (@Scale.k_upper c)))
   have q1185 := Oom.fuse_neg _ _ _ _ _ _ q1179 rfl rfl rfl false false q1184
   have q1186 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 63)
   have q1187 := Oom.fuse_cancel _ _ _ _ _ _ q1186 q806 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1188 := Oom.fuse_both _ _ _ _ _ _ q1187 Oom.dotU (Int.negSucc 3) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q1189 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q936 q945)
   have q1190 := Oom.fuse_pos _ _ _ _ _ _ q1188 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1189
   have q1191 := Oom.fuse_cancel _ _ _ _ _ _ q1175 q1155 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1192 := Oom.fuse_both _ _ _ _ _ _ q1191 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 3) rfl
   have q1193 := Oom.fuse_neg _ _ _ _ _ _ q1192 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1190
   have q1194 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1174 q1185 q1193)
   have q1195 := Oom.fuse_cancel _ _ _ _ _ _ q1180 q1155 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1196 := Oom.fuse_both _ _ _ _ _ _ q1195 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
   have q1197 := Oom.fuse_pos _ _ _ _ _ _ q1196 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1194
   have q1198 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
   have q1199 := Oom.fuse_left _ _ _ _ _ _ q1159 (Oom.L (2 ^ c.R0)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1200 := Oom.fuse_cancel _ _ _ _ _ _ q1199 (Oom.L c.r0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1201 := Oom.fuse_both _ _ _ _ _ _ q1200 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1202 := Oom.fuse_cancel _ _ _ _ _ _ q1165 (Oom.L (2 ^ c.R0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1203 := Oom.fuse_both _ _ _ _ _ _ q1202 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1204 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R0)) q809)) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R0)))
   have q1205 := Oom.fuse_pos _ _ _ _ _ _ q1203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1204
   have q1206 := Oom.fuse_neg _ _ _ _ _ _ q1201 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1205
   let q1207 := Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R0)) Oom.dotZ
   have q1208 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.r0) q1207))) _ q1198 q1206
   have q1209 := Oom.fuse_cancel _ _ _ _ _ _ q1165 (Oom.L c.r0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1210 := Oom.fuse_both _ _ _ _ _ _ q1209 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1211 := Oom.fuse_pos _ _ _ _ _ _ q1210 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1208)
   have q1212 := Oom.fuse_left _ _ _ _ _ _ q1159 (Oom.L c.r0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1213 := Oom.fuse_cancel _ _ _ _ _ _ q1212 q1154 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1214 := Oom.fuse_both _ _ _ _ _ _ q1213 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1215 := Oom.fuse_neg _ _ _ _ _ _ q1214 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1211
   have q1216 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1154 (Oom.dot (Int.ofNat 1) (Oom.L c.r0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Layout.M_le c (layout g))) q1215
   have q1217 := Oom.fuse_pos _ _ _ _ _ _ q1169 rfl rfl rfl true _ q1197 (Oom.FM.Forward.toHolds _ _ q1216)
   have q1218 := Oom.fuse_neg _ _ _ _ _ _ q1164 rfl rfl rfl false false q1217
   have q1219 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q43 q54)
   have q1220 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1000000000000000000000000000000000063)
   have q1221 := Oom.fuse_cancel _ _ _ _ _ _ q1220 q25 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
   have q1222 := Oom.fuse_both _ _ _ _ _ _ q1221 Oom.dotU (Int.negSucc 62) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q1223 := Oom.fuse_pos _ _ _ _ _ _ q1222 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1219
   have q1224 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q74 q84)
   have q1225 := Oom.fuse_right _ _ _ _ _ _ q50 q25 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
   have q1226 := Oom.fuse_cancel _ _ _ _ _ _ q1225 q56 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1227 := Oom.fuse_both _ _ _ _ _ _ q1226 Oom.dotU (Int.negSucc 62) (Int.ofNat 0) (Int.negSucc 62) (@Eq.refl ℤ (Int.negSucc 62))
   have q1228 := Oom.fuse_pos _ _ _ _ _ _ q1227 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1223 q1224
   have q1229 := Oom.fuse_left _ _ _ _ _ _ q50 q56 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1230 := Oom.fuse_cancel _ _ _ _ _ _ q1229 q806 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1231 := Oom.fuse_both _ _ _ _ _ _ q1230 Oom.dotU (Int.negSucc 3) (Int.negSucc 58) (Int.negSucc 62) rfl
   have q1232 := Oom.fuse_pos _ _ _ _ _ _ q1231 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1228 q1189
   have q1233 := Oom.fuse_cancel _ _ _ _ _ _ q1160 q1082 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1234 := Oom.fuse_both _ _ _ _ _ _ q1233 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
   have q1235 := Oom.fuse_neg _ _ _ _ _ _ q1234 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1232
   let q1237 := Oom.L (Nat.card (Fin f.b))
   let q1238 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1237 q10)
   let q1240 := Oom.dot (Int.ofNat 1) q1237 q1086
   let q1241 := Oom.dot (Int.ofNat 6) Oom.dotU q1240
   let q1242 := Oom.dot (Int.ofNat 1) q1237 (Oom.dot (Int.ofNat 1) q1082 (Oom.dot (Int.ofNat 1) q1032 (Oom.dot (Int.ofNat 1) q806 q677)))
   let q1243 := Oom.dot (Int.ofNat 22) Oom.dotU q1242
   let q1244 := Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.ofNat 1) q1237 (Oom.dot (Int.ofNat 1) q1082 (Oom.dot (Int.ofNat 1) q1004 q677)))
   let q1245 := Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.ofNat 1) q1237 (Oom.dot (Int.ofNat 1) q1082 (Oom.dot (Int.ofNat 1) q975 q677)))
   let q1246 := Oom.dot (Int.negSucc 0) q674 (Oom.dot (Int.negSucc 103) q146 (Oom.dot (Int.ofNat 3) q56 q13))
   let q1247 := Oom.dot (Int.ofNat 1) q1237 (Oom.dot (Int.ofNat 1) q1082 q1246)
   let q1248 := Oom.dot (Int.ofNat 8) Oom.dotU q1247
   let q1249 := Oom.dot (Int.ofNat 24) Oom.dotU (Oom.dot (Int.ofNat 1) q1237 (Oom.dot (Int.ofNat 1) q1082 (Oom.dot (Int.ofNat 1) q1032 (Oom.dot (Int.ofNat 1) q806 q1246))))
   let q1250 := Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.ofNat 1) q1237 (Oom.dot (Int.ofNat 1) q1082 (Oom.dot (Int.ofNat 1) q947 q1246)))
   have q1265 := Oom.fuse_cancel _ _ _ _ _ _ q50 (Oom.V q9) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1266 := Oom.fuse_left _ _ _ _ _ _ q1265 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1267 := Oom.fuse_left _ _ _ _ _ _ q1266 q674 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1268 := Oom.fuse_left _ _ _ _ _ _ q1267 q1082 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1269 := Oom.fuse_cancel _ _ _ _ _ _ q1268 q1237 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1270 := Oom.fuse_both _ _ _ _ _ _ q1269 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
   have q1272 := Oom.fuse_left _ _ _ _ _ _ q1267 q806 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1273 := Oom.fuse_left _ _ _ _ _ _ q1272 q1032 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1274 := Oom.fuse_left _ _ _ _ _ _ q1273 q1082 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1275 := Oom.fuse_cancel _ _ _ _ _ _ q1274 q1237 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1276 := Oom.fuse_both _ _ _ _ _ _ q1275 Oom.dotU (Int.ofNat 22) (Int.ofNat 0) (Int.ofNat 22) rfl
   have q1278 := Oom.fuse_left _ _ _ _ _ _ q1267 q1004 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1279 := Oom.fuse_left _ _ _ _ _ _ q1278 q1082 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1280 := Oom.fuse_cancel _ _ _ _ _ _ q1279 q1237 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1281 := Oom.fuse_both _ _ _ _ _ _ q1280 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q1283 := Oom.fuse_left _ _ _ _ _ _ q1267 q975 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1284 := Oom.fuse_left _ _ _ _ _ _ q1283 q1082 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1285 := Oom.fuse_cancel _ _ _ _ _ _ q1284 q1237 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1286 := Oom.fuse_both _ _ _ _ _ _ q1285 Oom.dotU (Int.ofNat 17) (Int.ofNat 0) (Int.ofNat 17) (@Eq.refl ℤ (Int.ofNat 17))
   have q1288 := Oom.fuse_left _ _ _ _ _ _ q1265 q56 (Int.ofNat 3) (Int.ofNat 3) rfl
   have q1289 := Oom.fuse_left _ _ _ _ _ _ q1288 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1290 := Oom.fuse_left _ _ _ _ _ _ q1289 q674 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1291 := Oom.fuse_left _ _ _ _ _ _ q1290 q1082 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1292 := Oom.fuse_cancel _ _ _ _ _ _ q1291 q1237 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1293 := Oom.fuse_both _ _ _ _ _ _ q1292 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) rfl
   have q1295 := Oom.fuse_left _ _ _ _ _ _ q1290 q806 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1296 := Oom.fuse_left _ _ _ _ _ _ q1295 q1032 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1297 := Oom.fuse_left _ _ _ _ _ _ q1296 q1082 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1298 := Oom.fuse_cancel _ _ _ _ _ _ q1297 q1237 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1299 := Oom.fuse_both _ _ _ _ _ _ q1298 Oom.dotU (Int.ofNat 24) (Int.ofNat 0) (Int.ofNat 24) rfl
   have q1301 := Oom.fuse_left _ _ _ _ _ _ q1290 q947 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1302 := Oom.fuse_left _ _ _ _ _ _ q1301 q1082 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1303 := Oom.fuse_cancel _ _ _ _ _ _ q1302 q1237 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1304 := Oom.fuse_both _ _ _ _ _ _ q1303 Oom.dotU (Int.ofNat 19) (Int.ofNat 0) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
   have q1308 := fun (q1236 : Oom.Miss false q1238 → False)
     (q1239 : Oom.Miss true q913 → Oom.Miss true q678 → Oom.Miss true q1085 → Oom.Miss true q1087 → Oom.Miss true q1241 → Oom.Miss true q1243 → Oom.Miss true q1244 → Oom.Miss true q1245 → Oom.Miss true q1248 → Oom.Miss true q1249 → Oom.Miss true q1250 → False)
     (q1251 : Oom.Miss true q913) (q1252 : Oom.Miss true q678) (q1253 : Oom.Miss true q1085) (q1254 : Oom.Miss true q1087) (q1255 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q1082 q1088))) (q1256 : Oom.Miss true
     (Oom.dot (Int.ofNat 22) Oom.dotU (Oom.dot (Int.ofNat 1) q1082 (Oom.dot (Int.ofNat 1) q1032 (Oom.dot (Int.ofNat 1) q806 q1088))))) (q1257 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.ofNat 1) q1082 (Oom.dot
     (Int.ofNat 1) q1004 q1088)))) (q1258 : Oom.Miss true (Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.ofNat 1) q1082 (Oom.dot (Int.ofNat 1) q975 q1088)))) (q1259 : Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot
     (Int.ofNat 1) q1082 q1089))) (q1260 : Oom.Miss true (Oom.dot (Int.ofNat 24) Oom.dotU (Oom.dot (Int.ofNat 1) q1082 (Oom.dot (Int.ofNat 1) q1032 (Oom.dot (Int.ofNat 1) q806 q1089))))) (q1261 : Oom.Miss true (Oom.dot
     (Int.ofNat 19) Oom.dotU (Oom.dot (Int.ofNat 1) q1082 (Oom.dot (Int.ofNat 1) q947 q1089)))) => have q1263 := (fun (q1262 : Oom.Miss false q1238) => q1236 q1262 :); have q1307 := (fun (q1264 : Oom.Holds false q1238) =>
     have q1271 := (Oom.fuse_pos _ _ _ _ _ _ q1270 rfl rfl rfl true _ q1255 q1264 :); have q1277 := (Oom.fuse_pos _ _ _ _ _ _ q1276 rfl rfl rfl true _ q1256 q1264 :);
     have q1282 := (Oom.fuse_pos _ _ _ _ _ _ q1281 rfl rfl rfl true _ q1257 q1264 :); have q1287 := (Oom.fuse_pos _ _ _ _ _ _ q1286 rfl rfl rfl true _ q1258 q1264 :);
     have q1294 := (Oom.fuse_pos _ _ _ _ _ _ q1293 rfl rfl rfl true _ q1259 q1264 :); have q1300 := (Oom.fuse_pos _ _ _ _ _ _ q1299 rfl rfl rfl true _ q1260 q1264 :);
     have q1305 := (Oom.fuse_pos _ _ _ _ _ _ q1304 rfl rfl rfl true _ q1261 q1264 :); (q1239 q1251 q1252 q1253 q1254 q1271 q1277 q1282 q1287 q1294 q1300 q1305 :) :); (Oom.pivot _ _ q1263 q1307 :)
   have q1309 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin f.b))
   have q1310 := Oom.fuse_right _ _ _ _ _ _ q44 (Oom.V q9) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1311 := Oom.fuse_left _ _ _ _ _ _ q1310 (Oom.L f.b) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1312 := Oom.fuse_cancel _ _ _ _ _ _ q1311 q1237 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1313 := Oom.fuse_both _ _ _ _ _ _ q1312 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1314 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.b_eq c f))
   have q1315 := Oom.fuse_left _ _ _ _ _ _ q1310 (Oom.V f.d) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1316 := Oom.L (2 ^ f.d)
   have q1317 := Oom.fuse_cancel _ _ _ _ _ _ q1315 q1316 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1318 := Oom.fuse_both _ _ _ _ _ _ q1317 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1319 := Oom.fuse_cancel _ _ _ _ _ _ q1265 (Oom.V f.d) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1320 := Oom.fuse_both _ _ _ _ _ _ q1319 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1321 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V f.d) q10)) q296
   have q1322 := Oom.fuse_pos _ _ _ _ _ _ q1320 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1321
   have q1323 := Oom.fuse_neg _ _ _ _ _ _ q1318 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1322
   have q1324 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1316 (Oom.dot (Int.ofNat 1) (Oom.V f.d) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ f.d))) q1323
   have q1325 := Oom.fuse_cancel _ _ _ _ _ _ q1265 q1316 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1326 := Oom.fuse_both _ _ _ _ _ _ q1325 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1327 := Oom.fuse_pos _ _ _ _ _ _ q1326 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1324)
   have q1328 := Oom.fuse_left _ _ _ _ _ _ q1310 q1316 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1329 := Oom.fuse_cancel _ _ _ _ _ _ q1328 (Oom.L f.b) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1330 := Oom.fuse_both _ _ _ _ _ _ q1329 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1331 := Oom.fuse_neg _ _ _ _ _ _ q1330 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1327
   have q1332 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L f.b) (Oom.dot (Int.ofNat 1) q1316 Oom.dotZ)))) _ q1314 q1331
   have q1333 := Oom.fuse_cancel _ _ _ _ _ _ q1265 (Oom.L f.b) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1334 := Oom.fuse_both _ _ _ _ _ _ q1333 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1335 := Oom.fuse_pos _ _ _ _ _ _ q1334 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1332)
   have q1336 := Oom.fuse_neg _ _ _ _ _ _ q1313 rfl rfl rfl false false q1335
   have q1337 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1237 (Oom.dot (Int.ofNat 1) (Oom.L f.b) Oom.dotZ)))) _ q1309 q1336
   let q1339 := Oom.L (Nat.clog 2 (Nat.card (Perm f)))
   let q1340 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1339 (Oom.dot (Int.ofNat 1) q674 q10))
   let q1342 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1339 q1086)
   have q1357 := Oom.fuse_cancel _ _ _ _ _ _ q1266 q674 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1358 := Oom.fuse_left _ _ _ _ _ _ q1357 q1082 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1359 := Oom.fuse_cancel _ _ _ _ _ _ q1358 q1339 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1360 := Oom.fuse_both _ _ _ _ _ _ q1359 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1364 := fun (q1338 : Oom.Miss false q1340 → False)
     (q1341 : Oom.Miss true q913 → Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1241 → Oom.Miss true q1243 → Oom.Miss true q1244 → Oom.Miss true q1245 → Oom.Miss true q1248 → Oom.Miss true q1249 → Oom.Miss true q1250 → False)
     (q1343 : Oom.Miss true q913) (q1344 : Oom.Miss true q678) (q1345 : Oom.Miss true q1085) (q1346 : Oom.Miss true q1087) (q1347 : Oom.Miss true q1241) (q1348 : Oom.Miss true q1243) (q1349 : Oom.Miss true q1244)
     (q1350 : Oom.Miss true q1245) (q1351 : Oom.Miss true q1248) (q1352 : Oom.Miss true q1249) (q1353 : Oom.Miss true q1250) => have q1355 := (fun (q1354 : Oom.Miss false q1340) => q1338 q1354 :); have q1363 := (fun
     (q1356 : Oom.Holds false q1340) => have q1361 := (Oom.fuse_pos _ _ _ _ _ _ q1360 rfl rfl rfl true _ q1345 q1356 :); (q1341 q1343 q1344 q1361 q1346 q1347 q1348 q1349 q1350 q1351 q1352 q1353 :) :); (Oom.pivot _ _ q1355 q1363 :)
   have q1365 := Oom.fuse_right _ _ _ _ _ _ q1310 q674 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q1366 := Oom.L (Nat.clog 2 (2 ^ width (Fin f.b → Fin f.b)))
   have q1367 := Oom.fuse_left _ _ _ _ _ _ q1365 q1366 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1368 := Oom.fuse_cancel _ _ _ _ _ _ q1367 q1339 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1369 := Oom.fuse_both _ _ _ _ _ _ q1368 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1371 := @width_pi _ _ _ (@Finite.of_fintype (Fin f.b) (Fin.fintype f.b)) (fun (q1370 : Fin f.b) => @instFinitePinFin f.b)
   have q1372 := @Finite.of_fintype (Fin f.b) (Fin.fintype f.b)
   have q1373 := @Eq.refl ℕ (@Finset.sum (Fin f.b) ℕ _ (@Finset.univ (Fin f.b) (Fintype.ofFinite (Fin f.b))) (fun i => width (Fin f.b)))
   have q1374 := Oom.eq_le (tally fun (i : Fin f.b) => width (Fin f.b)) _ q1373
   let q1376 := Oom.L (Nat.card (Fin f.b) * peak fun (i : Fin f.b) => width (Fin f.b))
   let q1377 := Oom.L (peak fun (i : Fin f.b) => width (Fin f.b))
   let q1378 := Oom.dot (Int.ofNat 1) q1237 Oom.dotZ
   have q1381 := fun (q1375 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1376 (Oom.dot (Int.ofNat 1) q1377 q1378)))) (q1379 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1376 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1376 _ _ _ (@Oom.Order.step _ _ q1237 q1377 _ q1378 rfl) rfl) q1375) q1379
   have q1382 := Oom.fuse_left _ _ _ _ _ _ q1365 q1237 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1383 := Oom.fuse_left _ _ _ _ _ _ q1382 q1377 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1384 := Oom.fuse_cancel _ _ _ _ _ _ q1383 q1376 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1385 := Oom.fuse_both _ _ _ _ _ _ q1384 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1386 := Oom.fuse_cancel _ _ _ _ _ _ q691 q674 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1387 := Oom.fuse_left _ _ _ _ _ _ q1386 q1237 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1388 := Oom.fuse_cancel _ _ _ _ _ _ q1387 q1377 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1389 := Oom.fuse_both _ _ _ _ _ _ q1388 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1391 := fun (q1390 : Fin f.b) => Nat.le_refl (width (Fin f.b))
   have q1392 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin f.b))
   have q1393 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (@Focus.b_eq c f))
   have q1394 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two f.d))
   have q1395 := Oom.fuse_left _ _ _ _ _ _ q793 q775 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1396 := Oom.fuse_cancel _ _ _ _ _ _ q1395 (Oom.L (Nat.clog 2 (2 ^ f.d))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1397 := Oom.fuse_both _ _ _ _ _ _ q1396 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1398 := Oom.fuse_cancel _ _ _ _ _ _ q797 q775 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1399 := Oom.fuse_both _ _ _ _ _ _ q1398 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1400 := Oom.fuse_pos _ _ _ _ _ _ q1399 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q803)
   have q1401 := Oom.fuse_neg _ _ _ _ _ _ q1397 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1400
   have q1402 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (2 ^ f.d))) (Oom.dot (Int.ofNat 1) q775 Oom.dotZ)))) _ q1394 q1401
   have q1403 := Oom.fuse_cancel _ _ _ _ _ _ q797 (Oom.L (Nat.clog 2 (2 ^ f.d))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1404 := Oom.fuse_both _ _ _ _ _ _ q1403 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1405 := Oom.fuse_pos _ _ _ _ _ _ q1404 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1402)
   have q1406 := Oom.fuse_left _ _ _ _ _ _ q793 (Oom.L (Nat.clog 2 (2 ^ f.d))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1407 := Oom.fuse_cancel _ _ _ _ _ _ q1406 (Oom.L (Nat.clog 2 f.b)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1408 := Oom.fuse_both _ _ _ _ _ _ q1407 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1409 := Oom.fuse_neg _ _ _ _ _ _ q1408 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1405
   have q1410 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 f.b)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (2 ^ f.d))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1393) q1409
   have q1411 := Oom.fuse_cancel _ _ _ _ _ _ q797 (Oom.L (Nat.clog 2 f.b)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1412 := Oom.fuse_both _ _ _ _ _ _ q1411 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1413 := Oom.fuse_pos _ _ _ _ _ _ q1412 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1410)
   have q1414 := Oom.fuse_left _ _ _ _ _ _ q793 (Oom.L (Nat.clog 2 f.b)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1415 := Oom.fuse_cancel _ _ _ _ _ _ q1414 (Oom.L (width (Fin f.b))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1416 := Oom.fuse_both _ _ _ _ _ _ q1415 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1417 := Oom.fuse_neg _ _ _ _ _ _ q1416 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1413
   have q1418 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width (Fin f.b))) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 f.b)) Oom.dotZ)))) _ q1392 q1417
   have q1419 := Oom.fuse_cancel _ _ _ _ _ _ q797 (Oom.L (width (Fin f.b))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1420 := Oom.fuse_both _ _ _ _ _ _ q1419 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1421 := Oom.fuse_pos _ _ _ _ _ _ q1420 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1418)
   have q1422 := Oom.fuse_left _ _ _ _ _ _ q793 (Oom.L (width (Fin f.b))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1423 := Oom.fuse_cancel _ _ _ _ _ _ q1422 q1377 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1424 := Oom.fuse_both _ _ _ _ _ _ q1423 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1425 := Oom.fuse_neg _ _ _ _ _ _ q1424 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1421
   have q1426 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1377 (Oom.dot (Int.ofNat 1) (Oom.L (width (Fin f.b))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q1391)) q1425
   have q1427 := Oom.fuse_pos _ _ _ _ _ _ q1389 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ q1238 _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ q13 q10 _ q1265 q1237 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ q1238 q1337)) (Oom.FM.Forward.toHolds _ _ q1426)
   have q1428 := Oom.fuse_neg _ _ _ _ _ _ q1385 rfl rfl rfl false false q1427
   have q1429 := Oom.fuse_both _ _ _ _ _ _ q1386 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1430 := Oom.fuse_both _ _ _ _ _ _ q1265 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1431 := Oom.fuse_pos _ _ _ _ _ _ q1430 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor q9))
   have q1432 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor f.bits)
   have q1433 := Oom.fuse_pos _ _ _ _ _ _ q1429 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1431 q1432
   have q1434 := Oom.fuse_cancel _ _ _ _ _ _ q1365 q1376 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1435 := Oom.fuse_both _ _ _ _ _ _ q1434 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1436 := Oom.fuse_neg _ _ _ _ _ _ q1435 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1433
   have q1437 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1381 q1428 q1436)
   have q1438 := Oom.fuse_cancel _ _ _ _ _ _ q1265 q674 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1439 := Oom.fuse_cancel _ _ _ _ _ _ q1438 q1376 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1440 := Oom.fuse_both _ _ _ _ _ _ q1439 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1441 := Oom.fuse_pos _ _ _ _ _ _ q1440 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1437
   let q1442 := @Oom.L (@Finset.sum (Fin f.b) ℕ _ (@Finset.univ (Fin f.b) (Fintype.ofFinite (Fin f.b))) (fun i => width (Fin f.b)))
   have q1443 := Oom.fuse_left _ _ _ _ _ _ q1365 q1376 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1444 := Oom.fuse_cancel _ _ _ _ _ _ q1443 q1442 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1445 := Oom.fuse_both _ _ _ _ _ _ q1444 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1446 := Oom.fuse_neg _ _ _ _ _ _ q1445 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1441
   have q1447 := @Oom.sum_bound (Fin f.b) (Fintype.ofFinite (Fin f.b)) (fun i => width (Fin f.b))
   have q1448 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1442 (Oom.dot (Int.ofNat 1) q1376 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1447) q1446
   have q1449 := Oom.fuse_cancel _ _ _ _ _ _ q1438 q1442 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1450 := Oom.fuse_both _ _ _ _ _ _ q1449 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1451 := Oom.fuse_pos _ _ _ _ _ _ q1450 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1448)
   let q1452 := Oom.L (tally fun (i : Fin f.b) => width (Fin f.b))
   have q1453 := Oom.fuse_left _ _ _ _ _ _ q1365 q1442 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1454 := Oom.fuse_cancel _ _ _ _ _ _ q1453 q1452 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1455 := Oom.fuse_both _ _ _ _ _ _ q1454 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1456 := Oom.fuse_neg _ _ _ _ _ _ q1455 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1451
   have q1457 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1452 (Oom.dot (Int.ofNat 1) q1442 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1374) q1456
   have q1458 := Oom.fuse_cancel _ _ _ _ _ _ q1438 q1452 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1459 := Oom.fuse_both _ _ _ _ _ _ q1458 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1460 := Oom.fuse_pos _ _ _ _ _ _ q1459 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1457)
   let q1461 := Oom.L (width (Fin f.b → Fin f.b))
   have q1462 := Oom.fuse_left _ _ _ _ _ _ q1365 q1452 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1463 := Oom.fuse_cancel _ _ _ _ _ _ q1462 q1461 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1464 := Oom.fuse_both _ _ _ _ _ _ q1463 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1465 := Oom.fuse_neg _ _ _ _ _ _ q1464 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1460
   have q1466 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1461 (Oom.dot (Int.ofNat 1) q1452 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q1371)) q1465
   have q1467 := Oom.fuse_cancel _ _ _ _ _ _ q1438 q1461 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1468 := Oom.fuse_both _ _ _ _ _ _ q1467 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1469 := Oom.fuse_pos _ _ _ _ _ _ q1468 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1466)
   have q1470 := Oom.fuse_left _ _ _ _ _ _ q1365 q1461 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1471 := Oom.fuse_cancel _ _ _ _ _ _ q1470 q1366 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1472 := Oom.fuse_both _ _ _ _ _ _ q1471 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1473 := Oom.fuse_neg _ _ _ _ _ _ q1472 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1469
   have q1474 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1366 (Oom.dot (Int.ofNat 1) q1461 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.C.two _))) q1473
   have q1475 := Oom.fuse_cancel _ _ _ _ _ _ q1438 q1366 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1476 := Oom.fuse_both _ _ _ _ _ _ q1475 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1477 := Oom.fuse_pos _ _ _ _ _ _ q1476 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1474)
   have q1478 := Oom.fuse_neg _ _ _ _ _ _ q1369 rfl rfl rfl false false q1477
   have q1479 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1339 (Oom.dot (Int.ofNat 1) q1366 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.Push.cLog _ _ pi)) q1478
   let q1482 := Oom.dot (Int.ofNat 1) (Oom.L 1) q1240
   let q1483 := Oom.dot (Int.ofNat 5) Oom.dotU q1482
   have q1498 := Oom.fuse_left _ _ _ _ _ _ q691 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1499 := Oom.fuse_left _ _ _ _ _ _ q1498 q674 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1500 := Oom.fuse_left _ _ _ _ _ _ q1499 q1082 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1501 := Oom.fuse_left _ _ _ _ _ _ q1500 q1237 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1502 := Oom.fuse_cancel _ _ _ _ _ _ q1501 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1503 := Oom.fuse_both _ _ _ _ _ _ q1502 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) rfl
   have q1506 := Oom.fuse_left _ _ _ _ _ _ q691 q56 (Int.ofNat 3) (Int.ofNat 3) rfl
   have q1507 := Oom.fuse_left _ _ _ _ _ _ q1506 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1508 := Oom.fuse_left _ _ _ _ _ _ q1507 q674 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1509 := Oom.fuse_left _ _ _ _ _ _ q1508 q1082 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1510 := Oom.fuse_left _ _ _ _ _ _ q1509 q1237 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1511 := Oom.fuse_cancel _ _ _ _ _ _ q1510 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1512 := Oom.fuse_both _ _ _ _ _ _ q1511 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) rfl
   have q1517 := fun (q1480 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False)
     (q1481 : Oom.Miss true q913 → Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q1241 → Oom.Miss true q1243 → Oom.Miss true q1244 → Oom.Miss true q1245 → Oom.Miss true (Oom.dot
     (Int.ofNat 8) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) q1247)) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q1247) → Oom.Miss true q1249 → Oom.Miss true q1250 → False) (q1484 : Oom.Miss true q913) (q1485 : Oom.Miss true q678)
     (q1486 : Oom.Miss true q1342) (q1487 : Oom.Miss true q1087) (q1488 : Oom.Miss true q1241) (q1489 : Oom.Miss true q1243) (q1490 : Oom.Miss true q1244) (q1491 : Oom.Miss true q1245) (q1492 : Oom.Miss true q1248)
     (q1493 : Oom.Miss true q1249) (q1494 : Oom.Miss true q1250) => have q1496 := (fun (q1495 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q1480 q1495 :);
     have q1504 := (Oom.weaken true true (Int.ofNat 5) (Int.ofNat 6) q1240 rfl q1488 :); have q1514 := (Oom.weaken true true (Int.ofNat 7) (Int.ofNat 8) q1247 rfl q1492 :); have q1516 := (fun (q1497 : Oom.Holds false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => have q1505 := (Oom.fuse_pos _ _ _ _ _ _ q1503 rfl rfl rfl true _ q1504 q1497 :); have q1513 := (Oom.fuse_pos _ _ _ _ _ _ q1512 rfl rfl rfl true _ q1492 q1497 :);
     (q1481 q1484 q1485 q1486 q1487 q1505 q1488 q1489 q1490 q1491 q1513 q1514 q1493 q1494 :) :); (Oom.pivot _ _ q1496 q1516 :)
   have q1518 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
   let q1520 := Nat.card ((Fin q5 × q3.Site × q3.Site ⊕ Bool × Fin q4 × q3.Site) ⊕ Bool × Fin c.k)
   let q1521 := Oom.L q1520
   let q1522 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q1521 (Oom.dot (Int.ofNat 3) q56 Oom.dotZ))
   let q1524 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1521 q1482)
   let q1525 := Oom.dot (Int.ofNat 1) q1521 q1240
   let q1526 := Oom.dot (Int.ofNat 4) Oom.dotU q1525
   let q1527 := Oom.dot (Int.ofNat 21) Oom.dotU (Oom.dot (Int.ofNat 1) q1521 q1242)
   let q1528 := Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.ofNat 1) q1521 (Oom.dot (Int.ofNat 1) q1237 (Oom.dot (Int.ofNat 1) q1082 (Oom.dot (Int.ofNat 1) q947 q677))))
   have q1545 := Oom.fuse_right _ _ _ _ _ _ q691 q56 (Int.ofNat 3) (Int.ofNat 3) rfl
   have q1546 := Oom.fuse_left _ _ _ _ _ _ q1545 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1547 := Oom.fuse_left _ _ _ _ _ _ q1546 q674 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1548 := Oom.fuse_left _ _ _ _ _ _ q1547 q1082 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1549 := Oom.fuse_left _ _ _ _ _ _ q1548 q1237 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1550 := Oom.fuse_left _ _ _ _ _ _ q1549 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1551 := Oom.fuse_cancel _ _ _ _ _ _ q1550 q1521 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1552 := Oom.fuse_both _ _ _ _ _ _ q1551 Oom.dotU (Int.ofNat 5) (Int.ofNat 3) (Int.ofNat 8) rfl
   have q1554 := Oom.fuse_left _ _ _ _ _ _ q1547 q806 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1555 := Oom.fuse_left _ _ _ _ _ _ q1554 q1032 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1556 := Oom.fuse_left _ _ _ _ _ _ q1555 q1082 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1557 := Oom.fuse_left _ _ _ _ _ _ q1556 q1237 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1558 := Oom.fuse_cancel _ _ _ _ _ _ q1557 q1521 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1559 := Oom.fuse_both _ _ _ _ _ _ q1558 Oom.dotU (Int.ofNat 21) (Int.ofNat 3) (Int.ofNat 24) rfl
   have q1561 := Oom.fuse_left _ _ _ _ _ _ q1547 q947 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1562 := Oom.fuse_left _ _ _ _ _ _ q1561 q1082 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1563 := Oom.fuse_left _ _ _ _ _ _ q1562 q1237 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1564 := Oom.fuse_cancel _ _ _ _ _ _ q1563 q1521 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1565 := Oom.fuse_both _ _ _ _ _ _ q1564 Oom.dotU (Int.ofNat 16) (Int.ofNat 3) (Int.ofNat 19) rfl
   have q1569 := fun (q1519 : Oom.Miss false q1522 → False)
     (q1523 : Oom.Miss true q913 → Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q1241 → Oom.Miss true q1243 → Oom.Miss true q1244 → Oom.Miss true q1245 → Oom.Miss true q1524 → Oom.Miss true q1526 → Oom.Miss true q1527 → Oom.Miss true q1528 → False)
     (q1529 : Oom.Miss true q913) (q1530 : Oom.Miss true q678) (q1531 : Oom.Miss true q1342) (q1532 : Oom.Miss true q1087) (q1533 : Oom.Miss true q1483) (q1534 : Oom.Miss true q1241) (q1535 : Oom.Miss true q1243)
     (q1536 : Oom.Miss true q1244) (q1537 : Oom.Miss true q1245) (q1538 : Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) q1247))) (q1539 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU q1247))
     (q1540 : Oom.Miss true q1249) (q1541 : Oom.Miss true q1250) => have q1543 := (fun (q1542 : Oom.Miss false q1522) => q1519 q1542 :); have q1568 := (fun (q1544 : Oom.Holds false q1522) =>
     have q1553 := (Oom.fuse_pos _ _ _ _ _ _ q1552 rfl rfl rfl true _ q1538 q1544 :); have q1560 := (Oom.fuse_pos _ _ _ _ _ _ q1559 rfl rfl rfl true _ q1540 q1544 :);
     have q1566 := (Oom.fuse_pos _ _ _ _ _ _ q1565 rfl rfl rfl true _ q1541 q1544 :); (q1523 q1529 q1530 q1531 q1532 q1533 q1534 q1535 q1536 q1537 q1553 (@Oom.fuse_pos _ _ _ q1526 q1522 _ (@Oom.fuse_both _ _ _ q1525 _ q1247
     (@Oom.fuse_cancel _ _ _ q1240 _ q1247 q1549 q1521 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1539 q1544) q1560 q1566 :) :); (Oom.pivot _ _ q1543 q1568 :)
   have q1570 := @Finite.instProd _ _ (@Euc.Frame.finite c.k q3) (@Euc.Frame.finite c.k q3)
   have q1571 := @Finite.instProd _ _ (@Finite.of_fintype (Fin q5) (Fin.fintype q5)) q1570
   have q1572 := @Finite.instProd _ _ (@Finite.of_fintype (Fin q4) (Fin.fintype q4)) (@Euc.Frame.finite c.k q3)
   have q1573 := @Finite.instSum _ _ q1571 (@Finite.instProd _ _ Bool.instFinite q1572)
   have q1574 := @Finite.instProd _ _ Bool.instFinite (@Finite.of_fintype (Fin c.k) (Fin.fintype c.k))
   have q1575 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Nat.card_sum _ _ q1573 q1574))
   have q1576 := Oom.fuse_right _ _ _ _ _ _ q44 q56 (Int.ofNat 3) (Int.negSucc 2) rfl
   let q1577 := Nat.card (Fin q5 × q3.Site × q3.Site ⊕ Bool × Fin q4 × q3.Site)
   let q1578 := Oom.L (q1577 + Nat.card (Bool × Fin c.k))
   have q1579 := Oom.fuse_left _ _ _ _ _ _ q1576 q1578 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1580 := Oom.fuse_cancel _ _ _ _ _ _ q1579 q1521 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1581 := Oom.fuse_both _ _ _ _ _ _ q1580 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q1582 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1577 + Nat.card (Bool × Fin c.k)))
   let q1583 := Nat.card (Fin q5 × q3.Site × q3.Site)
   let q1584 := Nat.card (Bool × Fin q4 × q3.Site)
   have q1585 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1583 + q1584))
   let q1587 := Nat.card (q3.Site × q3.Site)
   let q1588 := Oom.L (Nat.card (Fin q5) * q1587)
   let q1589 := Oom.L q1587
   let q1590 := Oom.L (Nat.card (Fin q5))
   have q1593 := fun (q1586 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1588 (Oom.dot (Int.ofNat 1) q1589 (Oom.dot (Int.ofNat 1) q1590 Oom.dotZ))))) (q1591 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1588 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q1587 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1588 _ _ _ (@Oom.Order.step _ _ q1590 q1589 _ _ rfl) rfl) q1586) q1591
   have q1594 := Oom.fuse_left _ _ _ _ _ _ q1576 q1590 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1595 := Oom.fuse_left _ _ _ _ _ _ q1594 q1589 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1596 := Oom.fuse_cancel _ _ _ _ _ _ q1595 q1588 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1597 := Oom.fuse_both _ _ _ _ _ _ q1596 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1598 := Oom.fuse_both _ _ _ _ _ _ q50 q56 (Int.negSucc 2) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q1599 := Oom.fuse_left _ _ _ _ _ _ q1598 q1590 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1600 := Oom.fuse_cancel _ _ _ _ _ _ q1599 q1589 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1601 := Oom.fuse_both _ _ _ _ _ _ q1600 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1602 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q5))
   have q1603 := Oom.Laws.L_leRow _ _ (@Base.P_m c.k c.M g.toBase)
   have q1604 := Oom.fuse_cancel _ _ _ _ _ _ q1212 (Oom.L g.P) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1605 := Oom.fuse_both _ _ _ _ _ _ q1604 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1606 := Oom.fuse_neg _ _ _ _ _ _ q1605 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1211
   have q1607 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L g.P) (Oom.dot (Int.ofNat 1) (Oom.L c.r0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@P_upper c g)) q1606
   have q1608 := Oom.fuse_cancel _ _ _ _ _ _ q1165 (Oom.L g.P) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1609 := Oom.fuse_both _ _ _ _ _ _ q1608 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1610 := Oom.fuse_pos _ _ _ _ _ _ q1609 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1607)
   have q1611 := Oom.fuse_left _ _ _ _ _ _ q1159 (Oom.L g.P) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1612 := Oom.L q4
   have q1613 := Oom.fuse_cancel _ _ _ _ _ _ q1611 q1612 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1614 := Oom.fuse_both _ _ _ _ _ _ q1613 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1615 := Oom.fuse_neg _ _ _ _ _ _ q1614 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1610
   have q1616 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1612 (Oom.dot (Int.ofNat 1) (Oom.L g.P) Oom.dotZ)))) _ q1603 q1615
   have q1617 := Oom.fuse_cancel _ _ _ _ _ _ q1165 q1612 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1618 := Oom.fuse_both _ _ _ _ _ _ q1617 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1619 := Oom.fuse_pos _ _ _ _ _ _ q1618 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1616)
   have q1620 := Oom.fuse_left _ _ _ _ _ _ q1159 q1612 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1621 := Oom.L q5
   have q1622 := Oom.fuse_cancel _ _ _ _ _ _ q1620 q1621 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1623 := Oom.fuse_both _ _ _ _ _ _ q1622 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1624 := Oom.fuse_neg _ _ _ _ _ _ q1623 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1619
   have q1625 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
   have q1626 := Oom.fuse_right _ _ _ _ _ _ q1625 q25 (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q1627 := Oom.fuse_cancel _ _ _ _ _ _ q1626 q56 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1628 := Oom.fuse_both _ _ _ _ _ _ q1627 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1629 := Oom.fuse_pos _ _ _ _ _ _ q1628 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ q27 _ (@Oom.fuse_both _ _ _ _ q26 _ (@Oom.fuse_cancel _ _ _ _ _ _ q1625 q25 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
     (Int.negSucc 999999999999999999))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1219) q1224
   have q1630 := Oom.fuse_cancel _ _ _ _ _ _ q1229 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1631 := Oom.fuse_both _ _ _ _ _ _ q1630 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1632 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q1518
   have q1633 := Oom.fuse_pos _ _ _ _ _ _ q1631 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1629 q1632
   have q1634 := Oom.fuse_left _ _ _ _ _ _ q1159 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1635 := Oom.fuse_cancel _ _ _ _ _ _ q1634 q1621 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1636 := Oom.fuse_both _ _ _ _ _ _ q1635 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1637 := Oom.fuse_neg _ _ _ _ _ _ q1636 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1633
   have q1638 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1621 (Oom.dot (Int.ofNat 1) q1612 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1621
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q1602 q1624 q1637
   have q1639 := Oom.fuse_cancel _ _ _ _ _ _ q1165 q1621 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1640 := Oom.fuse_both _ _ _ _ _ _ q1639 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1641 := Oom.fuse_pos _ _ _ _ _ _ q1640 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1638)
   have q1642 := Oom.fuse_left _ _ _ _ _ _ q1159 q1621 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1643 := Oom.fuse_cancel _ _ _ _ _ _ q1642 q1590 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1644 := Oom.fuse_both _ _ _ _ _ _ q1643 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1645 := Oom.fuse_neg _ _ _ _ _ _ q1644 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1641
   have q1646 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1590 (Oom.dot (Int.ofNat 1) q1621 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ q5 (@Oom.eq_le _ q5 (@Nat.card_fin q5))) q1645
   have q1647 := Oom.fuse_cancel _ _ _ _ _ _ q1165 q1590 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1648 := Oom.fuse_both _ _ _ _ _ _ q1647 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1649 := Oom.fuse_pos _ _ _ _ _ _ q1648 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1646)
   have q1650 := Oom.fuse_right _ _ _ _ _ _ q44 q56 (Int.ofNat 2) (Int.negSucc 1) rfl
   let q1651 := Nat.card q3.Site
   let q1652 := Oom.L (q1651 * q1651)
   have q1653 := Oom.fuse_left _ _ _ _ _ _ q1650 q1652 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1654 := Oom.fuse_cancel _ _ _ _ _ _ q1653 q1589 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1655 := Oom.fuse_both _ _ _ _ _ _ q1654 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q1657 := Oom.L q1651
   have q1660 := fun (q1656 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1652 (Oom.dot (Int.ofNat 2) q1657 Oom.dotZ)))) (q1658 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1652 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q1651 q1651 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1652 _ _ _ (@Oom.Order.add _ _ _ q1657 _ rfl) rfl) q1656) q1658
   have q1661 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
   have q1662 := Oom.fuse_right _ _ _ _ _ _ q1661 q56 (Int.ofNat 2) (Int.negSucc 0) rfl
   have q1663 := Oom.fuse_left _ _ _ _ _ _ q1662 q1657 (Int.ofNat 2) (Int.ofNat 1) rfl
   have q1664 := Oom.fuse_cancel _ _ _ _ _ _ q1663 q1652 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1665 := Oom.fuse_both _ _ _ _ _ _ q1664 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1666 := Oom.Laws.L_leRow _ _ (@Base.P_site c.k c.M g.toBase)
   have q1667 := Oom.fuse_cancel _ _ _ _ _ _ q1611 q1657 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1668 := Oom.fuse_both _ _ _ _ _ _ q1667 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1669 := Oom.fuse_neg _ _ _ _ _ _ q1668 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1610
   have q1670 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1657 (Oom.dot (Int.ofNat 1) (Oom.L g.P) Oom.dotZ)))) _ q1666 q1669
   have q1671 := Oom.fuse_cancel _ _ _ _ _ _ q1165 q1657 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1672 := Oom.fuse_both _ _ _ _ _ _ q1671 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1673 := Oom.fuse_pos _ _ _ _ _ _ q1672 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1670)
   have q1674 := Oom.fuse_neg _ _ _ _ _ _ q1665 rfl rfl rfl false false q1673
   have q1675 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000) (Int.ofNat 2000000000000000000000000000000000001)
   have q1676 := Oom.fuse_cancel _ _ _ _ _ _ q1675 q25 (Int.negSucc 1999999999999999999) (Int.ofNat 1) rfl
   have q1677 := Oom.fuse_both _ _ _ _ _ _ q1676 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q1678 := Oom.fuse_pos _ _ _ _ _ _ q1677 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1219
   have q1679 := Oom.fuse_right _ _ _ _ _ _ q854 q25 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999) rfl
   have q1680 := Oom.fuse_cancel _ _ _ _ _ _ q1679 q56 (Int.negSucc 1) (Int.ofNat 1) rfl
   have q1681 := Oom.fuse_both _ _ _ _ _ _ q1680 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1682 := Oom.fuse_pos _ _ _ _ _ _ q1681 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1678 q1224
   have q1683 := Oom.fuse_cancel _ _ _ _ _ _ q1650 q1652 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1684 := Oom.fuse_both _ _ _ _ _ _ q1683 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1685 := Oom.fuse_neg _ _ _ _ _ _ q1684 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1682
   have q1686 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1660 q1674 q1685)
   have q1687 := Oom.fuse_cancel _ _ _ _ _ _ q50 q56 (Int.negSucc 1) (Int.ofNat 2) rfl
   have q1688 := Oom.fuse_cancel _ _ _ _ _ _ q1687 q1652 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1689 := Oom.fuse_both _ _ _ _ _ _ q1688 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1690 := Oom.fuse_pos _ _ _ _ _ _ q1689 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1686
   have q1691 := Oom.fuse_neg _ _ _ _ _ _ q1655 rfl rfl rfl false false q1690
   have q1692 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1589 (Oom.dot (Int.ofNat 1) q1652 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1587 _ (@Oom.eq_le q1587 _ (@Nat.card_prod _ _))) q1691
   have q1693 := Oom.fuse_pos _ _ _ _ _ _ q1601 rfl rfl rfl true _ q1649 (Oom.FM.Forward.toHolds _ _ q1692)
   have q1694 := Oom.fuse_neg _ _ _ _ _ _ q1597 rfl rfl rfl false false q1693
   have q1695 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 2)
   have q1696 := Oom.fuse_right _ _ _ _ _ _ q1695 q25 (Int.negSucc 999999999999999999) (Int.negSucc 1499999999999999999) rfl
   have q1697 := Oom.fuse_cancel _ _ _ _ _ _ q1696 q56 (Int.negSucc 2) (Int.ofNat 1) rfl
   have q1698 := Oom.fuse_both _ _ _ _ _ _ q1697 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1))
   have q1699 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1500000000000000000) (Int.ofNat 1500000000000000000000000000000000001)
   have q1700 := Oom.fuse_cancel _ _ _ _ _ _ q1699 q25 (Int.negSucc 1499999999999999999) (Int.ofNat 1) rfl
   have q1701 := Oom.fuse_both _ _ _ _ _ _ q1700 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q1702 := Oom.fuse_pos _ _ _ _ _ _ q1701 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1219
   have q1703 := Oom.fuse_pos _ _ _ _ _ _ q1698 rfl rfl rfl true _ q1702 q1224
   have q1704 := Oom.fuse_cancel _ _ _ _ _ _ q1576 q1588 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1705 := Oom.fuse_both _ _ _ _ _ _ q1704 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
   have q1706 := Oom.fuse_neg _ _ _ _ _ _ q1705 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1703
   have q1707 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1593 q1694 q1706)
   have q1708 := Oom.fuse_cancel _ _ _ _ _ _ q50 q56 (Int.negSucc 2) (Int.ofNat 3) rfl
   have q1709 := Oom.fuse_cancel _ _ _ _ _ _ q1708 q1588 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1710 := Oom.fuse_both _ _ _ _ _ _ q1709 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1711 := Oom.fuse_pos _ _ _ _ _ _ q1710 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1707
   have q1712 := Oom.fuse_left _ _ _ _ _ _ q1576 q1588 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1713 := Oom.L q1583
   have q1714 := Oom.fuse_cancel _ _ _ _ _ _ q1712 q1713 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1715 := Oom.fuse_both _ _ _ _ _ _ q1714 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1716 := Oom.fuse_neg _ _ _ _ _ _ q1715 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1711
   have q1717 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1713 (Oom.dot (Int.ofNat 1) q1588 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1583 _ (@Oom.eq_le q1583 _ (@Nat.card_prod _ _))) q1716
   have q1718 := Oom.fuse_cancel _ _ _ _ _ _ q1708 q1713 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1719 := Oom.fuse_both _ _ _ _ _ _ q1718 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1720 := Oom.fuse_pos _ _ _ _ _ _ q1719 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1717)
   have q1721 := Oom.fuse_left _ _ _ _ _ _ q1576 q1713 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1722 := Oom.L (q1583 + q1584)
   have q1723 := Oom.fuse_cancel _ _ _ _ _ _ q1721 q1722 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1724 := Oom.fuse_both _ _ _ _ _ _ q1723 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1725 := Oom.fuse_neg _ _ _ _ _ _ q1724 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1720
   let q1727 := Nat.card (Fin q4 × q3.Site)
   let q1728 := Oom.L (Nat.card Bool * q1727)
   let q1729 := Oom.L q1727
   have q1732 := fun (q1726 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1728 (Oom.dot (Int.ofNat 1) q1729 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ))))) (q1730 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1728 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q1727 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1728 _ _ _ (@Oom.Order.step _ _ _ q1729 _ _ rfl) rfl) q1726) q1730
   have q1733 := Oom.fuse_left _ _ _ _ _ _ q1650 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1734 := Oom.fuse_left _ _ _ _ _ _ q1733 q1729 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1735 := Oom.fuse_cancel _ _ _ _ _ _ q1734 q1728 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1736 := Oom.fuse_both _ _ _ _ _ _ q1735 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1737 := Oom.fuse_cancel _ _ _ _ _ _ q50 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1738 := Oom.fuse_both _ _ _ _ _ _ q1737 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1739 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ Oom.card_bool)
   have q1740 := Oom.fuse_left _ _ _ _ _ _ q44 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1741 := Oom.fuse_cancel _ _ _ _ _ _ q1740 (Oom.L (Nat.card Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1742 := Oom.fuse_both _ _ _ _ _ _ q1741 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1743 := Oom.fuse_cancel _ _ _ _ _ _ q50 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1744 := Oom.fuse_both _ _ _ _ _ _ q1743 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1745 := Oom.fuse_pos _ _ _ _ _ _ q1744 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
   have q1746 := Oom.fuse_neg _ _ _ _ _ _ q1742 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1745
   have q1747 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ q1739 q1746
   have q1748 := Oom.fuse_pos _ _ _ _ _ _ q1738 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1747)
   let q1749 := Nat.card (Fin q4)
   have q1750 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (q1749 * q1651))
   let q1751 := Oom.L (q1749 * q1651)
   have q1752 := Oom.fuse_left _ _ _ _ _ _ q1650 q1657 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1753 := Oom.fuse_left _ _ _ _ _ _ q1752 (Oom.L q1749) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1754 := Oom.fuse_cancel _ _ _ _ _ _ q1753 q1751 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1755 := Oom.fuse_both _ _ _ _ _ _ q1754 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1756 := Oom.fuse_both _ _ _ _ _ _ q50 q56 (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1757 := Oom.fuse_left _ _ _ _ _ _ q1756 q1657 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1758 := Oom.fuse_cancel _ _ _ _ _ _ q1757 (Oom.L q1749) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1759 := Oom.fuse_both _ _ _ _ _ _ q1758 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1760 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q4))
   have q1761 := Oom.fuse_cancel _ _ _ _ _ _ q1620 (Oom.L q1749) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1762 := Oom.fuse_both _ _ _ _ _ _ q1761 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1763 := Oom.fuse_neg _ _ _ _ _ _ q1762 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1619
   have q1764 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1749) (Oom.dot (Int.ofNat 1) q1612 Oom.dotZ)))) _ q1760 q1763
   have q1765 := Oom.fuse_pos _ _ _ _ _ _ q1759 rfl rfl rfl true _ q1673 (Oom.FM.Forward.toHolds _ _ q1764)
   have q1766 := Oom.fuse_neg _ _ _ _ _ _ q1755 rfl rfl rfl false false q1765
   have q1767 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1751 (Oom.dot (Int.ofNat 1) (Oom.L q1749) (Oom.dot (Int.ofNat 1) q1657 Oom.dotZ))))) (Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1751 Oom.dotZ))) _ (And.left q1750) q1766 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q1650 q1751 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
     (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1682)
   have q1768 := Oom.fuse_cancel _ _ _ _ _ _ q1687 q1751 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1769 := Oom.fuse_both _ _ _ _ _ _ q1768 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1770 := Oom.fuse_pos _ _ _ _ _ _ q1769 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1767)
   have q1771 := Oom.fuse_left _ _ _ _ _ _ q1650 q1751 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1772 := Oom.fuse_cancel _ _ _ _ _ _ q1771 q1729 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1773 := Oom.fuse_both _ _ _ _ _ _ q1772 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1774 := Oom.fuse_neg _ _ _ _ _ _ q1773 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1770
   have q1775 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1729 (Oom.dot (Int.ofNat 1) q1751 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1727 _ (@Oom.eq_le q1727 _ (@Nat.card_prod _ _))) q1774
   have q1776 := Oom.fuse_left _ _ _ _ _ _ q1687 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1777 := Oom.fuse_cancel _ _ _ _ _ _ q1776 q1729 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1778 := Oom.fuse_both _ _ _ _ _ _ q1777 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1779 := Oom.fuse_pos _ _ _ _ _ _ q1778 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1748 (Oom.FM.Forward.toHolds _ _ q1775)
   have q1780 := Oom.fuse_neg _ _ _ _ _ _ q1736 rfl rfl rfl false false q1779
   have q1781 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1000000000000000000000000000000000001)
   have q1782 := Oom.fuse_cancel _ _ _ _ _ _ q1781 q25 (Int.negSucc 999999999999999999) (Int.ofNat 1) rfl
   have q1783 := Oom.fuse_both _ _ _ _ _ _ q1782 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q1784 := Oom.fuse_pos _ _ _ _ _ _ q1783 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1219
   have q1785 := Oom.fuse_both _ _ _ _ _ _ q1226 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1786 := Oom.fuse_pos _ _ _ _ _ _ q1785 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1784 q1224
   have q1787 := Oom.fuse_cancel _ _ _ _ _ _ q1662 q1728 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1788 := Oom.fuse_both _ _ _ _ _ _ q1787 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1789 := Oom.fuse_neg _ _ _ _ _ _ q1788 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1786
   have q1790 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1732 q1780 q1789)
   have q1791 := Oom.fuse_cancel _ _ _ _ _ _ q1687 q1728 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1792 := Oom.fuse_both _ _ _ _ _ _ q1791 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1793 := Oom.fuse_pos _ _ _ _ _ _ q1792 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1790
   have q1794 := Oom.fuse_left _ _ _ _ _ _ q1650 q1728 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1795 := Oom.L q1584
   have q1796 := Oom.fuse_cancel _ _ _ _ _ _ q1794 q1795 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1797 := Oom.fuse_both _ _ _ _ _ _ q1796 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1798 := Oom.fuse_neg _ _ _ _ _ _ q1797 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1793
   have q1799 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1795 (Oom.dot (Int.ofNat 1) q1728 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1584 _ (@Oom.eq_le q1584 _ (@Nat.card_prod Bool _))) q1798
   have q1800 := Oom.fuse_cancel _ _ _ _ _ _ q1598 q1795 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1801 := Oom.fuse_both _ _ _ _ _ _ q1800 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1802 := Oom.fuse_pos _ _ _ _ _ _ q1801 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1629 (Oom.FM.Forward.toHolds _ _ q1799)
   have q1803 := Oom.fuse_left _ _ _ _ _ _ q1576 q1795 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1804 := Oom.fuse_cancel _ _ _ _ _ _ q1803 q1722 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1805 := Oom.fuse_both _ _ _ _ _ _ q1804 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1806 := Oom.fuse_neg _ _ _ _ _ _ q1805 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1802
   have q1807 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1722 (Oom.dot (Int.ofNat 1) q1713 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1722
     (Oom.dot (Int.ofNat 1) q1795 Oom.dotZ)))) _ (And.left q1585) q1725 q1806
   have q1808 := Oom.fuse_cancel _ _ _ _ _ _ q1708 q1722 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1809 := Oom.fuse_both _ _ _ _ _ _ q1808 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q1810 := Oom.fuse_pos _ _ _ _ _ _ q1809 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1807)
   have q1811 := Oom.fuse_left _ _ _ _ _ _ q1576 q1722 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1812 := Oom.L q1577
   have q1813 := Oom.fuse_cancel _ _ _ _ _ _ q1811 q1812 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1814 := Oom.fuse_both _ _ _ _ _ _ q1813 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q1815 := Oom.fuse_neg _ _ _ _ _ _ q1814 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1810
   have q1816 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1812 (Oom.dot (Int.ofNat 1) q1722 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1577 _ (@Oom.eq_le q1577 _ (@Nat.card_sum _ _ q1571
     (@Finite.instProd _ _ Bool.instFinite q1572)))) q1815
   have q1817 := Oom.fuse_cancel _ _ _ _ _ _ q1708 q1812 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1818 := Oom.fuse_both _ _ _ _ _ _ q1817 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q1819 := Oom.fuse_pos _ _ _ _ _ _ q1818 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1816)
   have q1820 := Oom.fuse_left _ _ _ _ _ _ q1576 q1812 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1821 := Oom.fuse_cancel _ _ _ _ _ _ q1820 q1578 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1822 := Oom.fuse_both _ _ _ _ _ _ q1821 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q1823 := Oom.fuse_neg _ _ _ _ _ _ q1822 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1819
   have q1824 := Oom.fuse_left _ _ _ _ _ _ q50 q56 (Int.negSucc 2) (Int.negSucc 2) rfl
   have q1825 := Oom.fuse_right _ _ _ _ _ _ q1824 q806 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1826 := Oom.fuse_cancel _ _ _ _ _ _ q1825 (Oom.L (Nat.card (Bool × Fin c.k))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1827 := Oom.fuse_both _ _ _ _ _ _ q1826 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1828 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 1)
   have q1829 := Oom.fuse_both _ _ _ _ _ _ q1828 q25 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 2999999999999999998) rfl
   have q1830 := Oom.fuse_cancel _ _ _ _ _ _ q1829 q56 (Int.negSucc 2) (Int.ofNat 1) rfl
   have q1831 := Oom.fuse_both _ _ _ _ _ _ q1830 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1832 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2999999999999999999) (Int.ofNat 2999999999999999999000000000000000001)
   have q1833 := Oom.fuse_cancel _ _ _ _ _ _ q1832 q25 (Int.negSucc 2999999999999999998) (Int.ofNat 1) rfl
   have q1834 := Oom.fuse_both _ _ _ _ _ _ q1833 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q1835 := Oom.fuse_pos _ _ _ _ _ _ q1834 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1219
   have q1836 := Oom.fuse_pos _ _ _ _ _ _ q1831 rfl rfl rfl true _ q1835 q1224
   have q1837 := Oom.fuse_left _ _ _ _ _ _ q837 q56 (Int.negSucc 2) (Int.negSucc 2) rfl
   have q1838 := Oom.fuse_cancel _ _ _ _ _ _ q1837 q806 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1839 := Oom.fuse_both _ _ _ _ _ _ q1838 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1840 := Oom.fuse_pos _ _ _ _ _ _ q1839 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1836 (Oom.FM.Forward.toHolds _ _ q908)
   have q1841 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_prod Bool (Fin c.k)))
   let q1843 := Oom.L (Nat.card Bool * Nat.card (Fin c.k))
   have q1845 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card Bool * Nat.card (Fin c.k)))
   have q1847 := fun (q1842 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1843 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Fin c.k))) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) Oom.dotZ)))))
     (q1844 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1843 Oom.dotZ))) => And.left q1845 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1843 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1842) q1844
   have q1848 := Oom.fuse_left _ _ _ _ _ _ q1175 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1849 := Oom.fuse_left _ _ _ _ _ _ q1848 (Oom.L (Nat.card (Fin c.k))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1850 := Oom.fuse_cancel _ _ _ _ _ _ q1849 q1843 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1851 := Oom.fuse_both _ _ _ _ _ _ q1850 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1852 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin c.k))
   have q1853 := Oom.fuse_cancel _ _ _ _ _ _ q1180 (Oom.L c.k) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1854 := Oom.fuse_both _ _ _ _ _ _ q1853 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1855 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.k) (Oom.dot (Int.ofNat 1) q806 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (Scale.k_upper c))
   have q1856 := Oom.fuse_pos _ _ _ _ _ _ q1854 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1855
   have q1857 := Oom.fuse_left _ _ _ _ _ _ q1175 (Oom.L c.k) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1858 := Oom.fuse_cancel _ _ _ _ _ _ q1857 (Oom.L (Nat.card (Fin c.k))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1859 := Oom.fuse_both _ _ _ _ _ _ q1858 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1860 := Oom.fuse_neg _ _ _ _ _ _ q1859 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1856
   have q1861 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin c.k))) (Oom.dot (Int.ofNat 1) (Oom.L c.k) Oom.dotZ)))) _ q1852 q1860
   have q1862 := Oom.fuse_left _ _ _ _ _ _ q1180 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1863 := Oom.fuse_cancel _ _ _ _ _ _ q1862 (Oom.L (Nat.card (Fin c.k))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1864 := Oom.fuse_both _ _ _ _ _ _ q1863 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1865 := Oom.fuse_pos _ _ _ _ _ _ q1864 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1748 (Oom.FM.Forward.toHolds _ _ q1861)
   have q1866 := Oom.fuse_neg _ _ _ _ _ _ q1851 rfl rfl rfl false false q1865
   have q1867 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 61)
   have q1868 := Oom.fuse_cancel _ _ _ _ _ _ q1867 q806 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1869 := Oom.fuse_both _ _ _ _ _ _ q1868 Oom.dotU (Int.negSucc 1) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q1870 := Oom.fuse_pos _ _ _ _ _ _ q1869 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1189
   have q1871 := Oom.fuse_cancel _ _ _ _ _ _ q1175 q1843 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1872 := Oom.fuse_both _ _ _ _ _ _ q1871 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
   have q1873 := Oom.fuse_neg _ _ _ _ _ _ q1872 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1870
   have q1874 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1847 q1866 q1873)
   have q1875 := Oom.fuse_cancel _ _ _ _ _ _ q1180 q1843 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1876 := Oom.fuse_both _ _ _ _ _ _ q1875 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1877 := Oom.fuse_pos _ _ _ _ _ _ q1876 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1874
   have q1878 := Oom.fuse_left _ _ _ _ _ _ q1175 q1843 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1879 := Oom.fuse_cancel _ _ _ _ _ _ q1878 (Oom.L (Nat.card (Bool × Fin c.k))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1880 := Oom.fuse_both _ _ _ _ _ _ q1879 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1881 := Oom.fuse_neg _ _ _ _ _ _ q1880 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1877
   have q1882 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Bool × Fin c.k))) (Oom.dot (Int.ofNat 1) q1843 Oom.dotZ)))) _ q1841 q1881
   have q1883 := Oom.fuse_pos _ _ _ _ _ _ q1827 rfl rfl rfl true _ q1840 (Oom.FM.Forward.toHolds _ _ q1882)
   have q1884 := Oom.fuse_left _ _ _ _ _ _ q1576 (Oom.L (Nat.card (Bool × Fin c.k))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1885 := Oom.fuse_cancel _ _ _ _ _ _ q1884 q1578 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1886 := Oom.fuse_both _ _ _ _ _ _ q1885 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q1887 := Oom.fuse_neg _ _ _ _ _ _ q1886 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1883
   have q1888 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1578 (Oom.dot (Int.ofNat 1) q1812 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1578
     (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Bool × Fin c.k))) Oom.dotZ)))) _ (And.left q1582) q1823 q1887
   have q1889 := Oom.fuse_cancel _ _ _ _ _ _ q1708 q1578 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1890 := Oom.fuse_both _ _ _ _ _ _ q1889 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) rfl
   have q1891 := Oom.fuse_pos _ _ _ _ _ _ q1890 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1888)
   have q1892 := Oom.fuse_neg _ _ _ _ _ _ q1581 rfl rfl rfl false false q1891
   have q1893 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1521 (Oom.dot (Int.ofNat 1) q1578 Oom.dotZ)))) _ q1575 q1892
   let q1895 := Oom.L (Nat.clog 2 c.h)
   let q1896 := Oom.dot (Int.ofNat 1) q1032 (Oom.dot (Int.ofNat 1) q806 Oom.dotZ)
   let q1897 := Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1895 q1896)
   let q1899 := Oom.dot (Int.negSucc 0) q1032 q912
   have q1916 := Oom.fuse_cancel _ _ _ _ _ _ q1180 q1032 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1917 := Oom.fuse_cancel _ _ _ _ _ _ q1916 q1895 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1918 := Oom.fuse_both _ _ _ _ _ _ q1917 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) rfl
   have q1922 := fun (q1894 : Oom.Miss false q1897 → False) (q1898 : Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU (Oom.dot
     (Int.ofNat 1) q1895 q1899)) → Oom.Miss true q913 → Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q1241 → Oom.Miss true q1243 → Oom.Miss true q1244 → Oom.Miss true q1245 → Oom.Miss true q1524 → Oom.Miss true q1526 → Oom.Miss true q1527 → Oom.Miss true q1528 → False)
     (q1900 : Oom.Miss true q913) (q1901 : Oom.Miss true q678) (q1902 : Oom.Miss true q1342) (q1903 : Oom.Miss true q1087) (q1904 : Oom.Miss true q1483) (q1905 : Oom.Miss true q1241) (q1906 : Oom.Miss true q1243)
     (q1907 : Oom.Miss true q1244) (q1908 : Oom.Miss true q1245) (q1909 : Oom.Miss true q1524) (q1910 : Oom.Miss true q1526) (q1911 : Oom.Miss true q1527) (q1912 : Oom.Miss true q1528) => have q1914 := (fun (q1913 : Oom.Miss false q1897) =>
     q1894 q1913 :); have q1921 := (fun (q1915 : Oom.Holds false q1897) => have q1919 := (Oom.fuse_pos _ _ _ _ _ _ q1918 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1915 :);
     (q1898 q1919 q1900 q1901 q1902 q1903 q1904 q1905 q1906 q1907 q1908 q1909 q1910 q1911 q1912 :) :); (Oom.pivot _ _ q1914 q1921 :)
   have q1923 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.h_eq c)))
   have q1924 := Oom.fuse_right _ _ _ _ _ _ q1175 q1032 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q1925 := Oom.L (Nat.clog 2 (c.p ^ shield 10000))
   have q1926 := Oom.fuse_left _ _ _ _ _ _ q1924 q1925 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1927 := Oom.fuse_cancel _ _ _ _ _ _ q1926 q1895 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1928 := Oom.fuse_both _ _ _ _ _ _ q1927 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
   let q1930 := Oom.L (Nat.clog 2 c.p * shield 10000)
   let q1931 := Oom.L (Nat.clog 2 c.p)
   have q1934 := fun (q1929 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1930 (Oom.dot (Int.ofNat 1) (Oom.L (shield 10000)) (Oom.dot (Int.ofNat 1) q1931 Oom.dotZ))))) (q1932 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1930 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1930 _ _ _ (@Oom.Order.step _ _ q1931 _ _ _ rfl) rfl) q1929) q1932
   have q1935 := Oom.fuse_left _ _ _ _ _ _ q1924 q1931 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1936 := Oom.fuse_left _ _ _ _ _ _ q1935 (Oom.L (shield 10000)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1937 := Oom.fuse_cancel _ _ _ _ _ _ q1936 q1930 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1938 := Oom.fuse_both _ _ _ _ _ _ q1937 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
   have q1939 := Oom.fuse_left _ _ _ _ _ _ q50 q806 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1940 := Oom.fuse_left _ _ _ _ _ _ q1939 q1032 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1941 := Oom.fuse_left _ _ _ _ _ _ q1940 q1931 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1942 := Oom.fuse_cancel _ _ _ _ _ _ q1941 (Oom.L (shield 10000)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1943 := Oom.fuse_both _ _ _ _ _ _ q1942 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) rfl
   have q1944 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.p_eq c)))
   have q1945 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dp))
   have q1946 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.dp_eq c))
   let q1948 := Oom.L (c.M * c.S)
   have q1950 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.M * c.S))
   have q1952 := fun (q1947 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1948 q1896))) (q1949 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1948 Oom.dotZ))) => And.left q1950
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1948 _ q1896 _ (@Oom.Order.step _ _ q806 q1032 _ _ rfl) rfl) q1947) q1949
   have q1953 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 355)
   have q1954 := Oom.fuse_cancel _ _ _ _ _ _ q1953 q806 (Int.negSucc 1) (Int.ofNat 1) rfl
   have q1955 := Oom.fuse_both _ _ _ _ _ _ q1954 Oom.dotU (Int.negSucc 236) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q1956 := Oom.fuse_pos _ _ _ _ _ _ q1955 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1189
   let q1958 := Oom.L (shield 1000000000000000000 * c.M)
   have q1960 := fun (q1957 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q947 (Oom.dot (Int.negSucc 0) q1958 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q1958 q947 _ _ rfl) q1957)
   have q1961 := Oom.fuse_right _ _ _ _ _ _ q44 q806 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1962 := Oom.fuse_left _ _ _ _ _ _ q1961 q1958 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1963 := Oom.fuse_cancel _ _ _ _ _ _ q1962 q947 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1964 := Oom.fuse_both _ _ _ _ _ _ q1963 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
   have q1969 := fun (q1965 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1958 (Oom.dot (Int.negSucc 0) q806 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))))) (q1966 : Oom.Miss false
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) (q1967 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q912)) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
     (@Oom.Order.ins _ q1958 _ _ _ (@Oom.Order.step _ _ _ q806 _ _ rfl) rfl) q1965) q1966 q1967
   have q1970 := Oom.fuse_cancel _ _ _ _ _ _ q937 q806 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1971 := Oom.fuse_cancel _ _ _ _ _ _ q1970 q1958 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1972 := Oom.fuse_both _ _ _ _ _ _ q1971 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
   have q1973 := Oom.fuse_neg _ _ _ _ _ _ q1972 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q944
   have q1974 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 60)
   have q1975 := Oom.fuse_cancel _ _ _ _ _ _ q1974 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1976 := Oom.fuse_both _ _ _ _ _ _ q1975 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q1977 := Oom.fuse_pos _ _ _ _ _ _ q1976 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q943
   let q1978 := Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) q1958 q912)
   have q1979 := Oom.FM.Forward.constImp (Oom.Miss false q1978) _ q1977
   have q1980 := Oom.fuse_cancel _ _ _ _ _ _ q1974 q806 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1981 := Oom.fuse_both _ _ _ _ _ _ q1980 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q1982 := Oom.fuse_pos _ _ _ _ _ _ q1981 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1189
   have q1983 := Oom.FM.Forward.constImp (Oom.Miss false q1978) _ q1982
   have q1984 := Oom.FM.Forward.lift3 _ _ _ _ q1969 q1973 q1979 q1983
   have q1985 := Oom.fuse_cancel _ _ _ _ _ _ q50 q806 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1986 := Oom.fuse_cancel _ _ _ _ _ _ q1985 q1958 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1987 := Oom.fuse_both _ _ _ _ _ _ q1986 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
   have q1988 := Oom.fuse_pos _ _ _ _ _ _ q1987 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1984)
   have q1989 := Oom.fuse_neg _ _ _ _ _ _ q1964 rfl rfl rfl false false q1988
   have q1990 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1960 q1989)
   have q1991 := Oom.fuse_both _ _ _ _ _ _ q50 q806 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 1) rfl
   have q1992 := Oom.fuse_cancel _ _ _ _ _ _ q1991 q947 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1993 := Oom.fuse_both _ _ _ _ _ _ q1992 Oom.dotU (Int.negSucc 177) (Int.negSucc 58) (Int.negSucc 236) rfl
   have q1994 := Oom.fuse_pos _ _ _ _ _ _ q1993 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1956 q1990
   let q1996 := Oom.L (shield 1000000000000000000 * c.R0)
   have q1998 := fun (q1995 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q975 (Oom.dot (Int.negSucc 0) q1996 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q1996 q975 _ _ rfl) q1995)
   have q1999 := Oom.fuse_right _ _ _ _ _ _ q44 q947 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2000 := Oom.fuse_left _ _ _ _ _ _ q1999 q1996 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2001 := Oom.fuse_cancel _ _ _ _ _ _ q2000 q975 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2002 := Oom.fuse_both _ _ _ _ _ _ q2001 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
   have q2007 := fun (q2003 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1996 (Oom.dot (Int.negSucc 0) q947 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))))) (q2004 : Oom.Miss false
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) (q2005 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q947 Oom.dotZ))) =>
     Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1996 _ _ _ (@Oom.Order.step _ _ _ q947 _ _ rfl) rfl) q2003) q2004 q2005
   have q2008 := Oom.fuse_cancel _ _ _ _ _ _ q937 q947 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2009 := Oom.fuse_cancel _ _ _ _ _ _ q2008 q1996 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2010 := Oom.fuse_both _ _ _ _ _ _ q2009 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
   have q2011 := Oom.fuse_neg _ _ _ _ _ _ q2010 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q944
   have q2012 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 119)
   have q2013 := Oom.fuse_cancel _ _ _ _ _ _ q2012 q806 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2014 := Oom.fuse_both _ _ _ _ _ _ q2013 Oom.dotU (Int.negSucc 59) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q2015 := Oom.fuse_pos _ _ _ _ _ _ q2014 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1189
   have q2016 := Oom.fuse_right _ _ _ _ _ _ q50 q806 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2017 := Oom.fuse_cancel _ _ _ _ _ _ q2016 q947 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2018 := Oom.fuse_both _ _ _ _ _ _ q2017 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) rfl
   have q2019 := Oom.fuse_pos _ _ _ _ _ _ q2018 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2015 q1990
   have q2020 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) q1996 (Oom.dot (Int.negSucc 0) q947 Oom.dotZ)))) _ q2019
   have q2021 := Oom.FM.Forward.lift3 _ _ _ _ q2007 q2011 (@Oom.FM.Forward.constImp _ _ q1977) q2020
   have q2022 := Oom.fuse_cancel _ _ _ _ _ _ q50 q947 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2023 := Oom.fuse_cancel _ _ _ _ _ _ q2022 q1996 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2024 := Oom.fuse_both _ _ _ _ _ _ q2023 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
   have q2025 := Oom.fuse_pos _ _ _ _ _ _ q2024 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2021)
   have q2026 := Oom.fuse_neg _ _ _ _ _ _ q2002 rfl rfl rfl false false q2025
   have q2027 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1998 q2026)
   have q2028 := Oom.fuse_right _ _ _ _ _ _ q1939 q947 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2029 := Oom.fuse_cancel _ _ _ _ _ _ q2028 q975 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2030 := Oom.fuse_both _ _ _ _ _ _ q2029 Oom.dotU (Int.negSucc 118) (Int.negSucc 58) (Int.negSucc 177) (@Eq.refl ℤ (Int.negSucc 177))
   have q2031 := Oom.fuse_pos _ _ _ _ _ _ q2030 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1994 q2027
   let q2033 := Oom.L (shield 1000000000000000000 * c.R)
   have q2035 := fun (q2032 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1004 (Oom.dot (Int.negSucc 0) q2033 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q2033 q1004 _ _ rfl) q2032)
   have q2036 := Oom.fuse_right _ _ _ _ _ _ q44 q975 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2037 := Oom.fuse_left _ _ _ _ _ _ q2036 q2033 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2038 := Oom.fuse_cancel _ _ _ _ _ _ q2037 q1004 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2039 := Oom.fuse_both _ _ _ _ _ _ q2038 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
   have q2044 := fun (q2040 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2033 (Oom.dot (Int.negSucc 0) q975 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))))) (q2041 : Oom.Miss false
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) (q2042 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q975 Oom.dotZ))) =>
     Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2033 _ _ _ (@Oom.Order.step _ _ _ q975 _ _ rfl) rfl) q2040) q2041 q2042
   have q2045 := Oom.fuse_cancel _ _ _ _ _ _ q937 q975 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2046 := Oom.fuse_cancel _ _ _ _ _ _ q2045 q2033 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2047 := Oom.fuse_both _ _ _ _ _ _ q2046 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
   have q2048 := Oom.fuse_neg _ _ _ _ _ _ q2047 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q944
   have q2049 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 178)
   have q2050 := Oom.fuse_cancel _ _ _ _ _ _ q2049 q806 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2051 := Oom.fuse_both _ _ _ _ _ _ q2050 Oom.dotU (Int.negSucc 118) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q2052 := Oom.fuse_pos _ _ _ _ _ _ q2051 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1189
   have q2053 := Oom.fuse_both _ _ _ _ _ _ q2017 Oom.dotU (Int.negSucc 59) (Int.negSucc 58) (Int.negSucc 118) rfl
   have q2054 := Oom.fuse_pos _ _ _ _ _ _ q2053 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2052 q1990
   have q2055 := Oom.fuse_right _ _ _ _ _ _ q50 q947 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2056 := Oom.fuse_cancel _ _ _ _ _ _ q2055 q975 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2057 := Oom.fuse_both _ _ _ _ _ _ q2056 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) rfl
   have q2058 := Oom.fuse_pos _ _ _ _ _ _ q2057 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2054 q2027
   have q2059 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) q2033 (Oom.dot (Int.negSucc 0) q975 Oom.dotZ)))) _ q2058
   have q2060 := Oom.FM.Forward.lift3 _ _ _ _ q2044 q2048 (@Oom.FM.Forward.constImp _ _ q1977) q2059
   have q2061 := Oom.fuse_cancel _ _ _ _ _ _ q50 q975 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2062 := Oom.fuse_cancel _ _ _ _ _ _ q2061 q2033 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2063 := Oom.fuse_both _ _ _ _ _ _ q2062 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
   have q2064 := Oom.fuse_pos _ _ _ _ _ _ q2063 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2060)
   have q2065 := Oom.fuse_neg _ _ _ _ _ _ q2039 rfl rfl rfl false false q2064
   have q2066 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2035 q2065)
   have q2067 := Oom.fuse_right _ _ _ _ _ _ q1939 q975 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2068 := Oom.fuse_cancel _ _ _ _ _ _ q2067 q1004 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2069 := Oom.fuse_both _ _ _ _ _ _ q2068 Oom.dotU (Int.negSucc 59) (Int.negSucc 58) (Int.negSucc 118) (@Eq.refl ℤ (Int.negSucc 118))
   have q2070 := Oom.fuse_pos _ _ _ _ _ _ q2069 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2031 q2066
   let q2072 := Oom.L (shield 1000000000000000000 * c.dS)
   have q2074 := fun (q2071 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1032 (Oom.dot (Int.negSucc 0) q2072 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q2072 q1032 _ _ rfl) q2071)
   have q2075 := Oom.fuse_right _ _ _ _ _ _ q44 q1004 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2076 := Oom.fuse_left _ _ _ _ _ _ q2075 q2072 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2077 := Oom.fuse_cancel _ _ _ _ _ _ q2076 q1032 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2078 := Oom.fuse_both _ _ _ _ _ _ q2077 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
   have q2083 := fun (q2079 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2072 (Oom.dot (Int.negSucc 0) q1004 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))))) (q2080 : Oom.Miss false
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) (q2081 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1004 Oom.dotZ))) =>
     Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2072 _ _ _ (@Oom.Order.step _ _ _ q1004 _ _ rfl) rfl) q2079) q2080 q2081
   have q2084 := Oom.fuse_cancel _ _ _ _ _ _ q937 q1004 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2085 := Oom.fuse_cancel _ _ _ _ _ _ q2084 q2072 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2086 := Oom.fuse_both _ _ _ _ _ _ q2085 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
   have q2087 := Oom.fuse_neg _ _ _ _ _ _ q2086 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q944
   have q2088 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 237)
   have q2089 := Oom.fuse_cancel _ _ _ _ _ _ q2088 q806 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2090 := Oom.fuse_both _ _ _ _ _ _ q2089 Oom.dotU (Int.negSucc 177) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q2091 := Oom.fuse_pos _ _ _ _ _ _ q2090 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1189
   have q2092 := Oom.fuse_both _ _ _ _ _ _ q2017 Oom.dotU (Int.negSucc 118) (Int.negSucc 58) (Int.negSucc 177) rfl
   have q2093 := Oom.fuse_pos _ _ _ _ _ _ q2092 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2091 q1990
   have q2094 := Oom.fuse_both _ _ _ _ _ _ q2056 Oom.dotU (Int.negSucc 59) (Int.negSucc 58) (Int.negSucc 118) rfl
   have q2095 := Oom.fuse_pos _ _ _ _ _ _ q2094 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2093 q2027
   have q2096 := Oom.fuse_right _ _ _ _ _ _ q50 q975 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2097 := Oom.fuse_cancel _ _ _ _ _ _ q2096 q1004 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2098 := Oom.fuse_both _ _ _ _ _ _ q2097 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) rfl
   have q2099 := Oom.fuse_pos _ _ _ _ _ _ q2098 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2095 q2066
   have q2100 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) q2072 (Oom.dot (Int.negSucc 0) q1004 Oom.dotZ)))) _ q2099
   have q2101 := Oom.FM.Forward.lift3 _ _ _ _ q2083 q2087 (@Oom.FM.Forward.constImp _ _ q1977) q2100
   have q2102 := Oom.fuse_cancel _ _ _ _ _ _ q50 q1004 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2103 := Oom.fuse_cancel _ _ _ _ _ _ q2102 q2072 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2104 := Oom.fuse_both _ _ _ _ _ _ q2103 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
   have q2105 := Oom.fuse_pos _ _ _ _ _ _ q2104 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2101)
   have q2106 := Oom.fuse_neg _ _ _ _ _ _ q2078 rfl rfl rfl false false q2105
   have q2107 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2074 q2106)
   have q2108 := Oom.fuse_right _ _ _ _ _ _ q1939 q1004 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2109 := Oom.fuse_cancel _ _ _ _ _ _ q2108 q1032 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2110 := Oom.fuse_both _ _ _ _ _ _ q2109 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) (@Eq.refl ℤ (Int.negSucc 59))
   have q2111 := Oom.fuse_pos _ _ _ _ _ _ q2110 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2070 q2107
   have q2112 := Oom.fuse_cancel _ _ _ _ _ _ q1924 q1948 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2113 := Oom.fuse_both _ _ _ _ _ _ q2112 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2114 := Oom.fuse_neg _ _ _ _ _ _ q2113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2111
   have q2115 := Oom.FM.Forward.lift2 _ _ _ q1952 (@Oom.FM.Forward.trivialImp _) q2114
   have q2116 := Oom.fuse_cancel _ _ _ _ _ _ q1916 q1948 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2117 := Oom.fuse_both _ _ _ _ _ _ q2116 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2118 := Oom.fuse_pos _ _ _ _ _ _ q2117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2115)
   have q2119 := Oom.fuse_left _ _ _ _ _ _ q1924 q1948 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2120 := Oom.fuse_cancel _ _ _ _ _ _ q2119 (Oom.L c.dp) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2121 := Oom.fuse_both _ _ _ _ _ _ q2120 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2122 := Oom.fuse_neg _ _ _ _ _ _ q2121 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2118
   have q2123 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dp) (Oom.dot (Int.ofNat 1) q1948 Oom.dotZ)))) _ q1946 q2122
   have q2124 := Oom.fuse_cancel _ _ _ _ _ _ q1916 (Oom.L c.dp) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2125 := Oom.fuse_both _ _ _ _ _ _ q2124 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2126 := Oom.fuse_pos _ _ _ _ _ _ q2125 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2123)
   have q2127 := Oom.fuse_left _ _ _ _ _ _ q1924 (Oom.L c.dp) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q2128 := Oom.L (Nat.clog 2 (2 ^ c.dp))
   have q2129 := Oom.fuse_cancel _ _ _ _ _ _ q2127 q2128 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2130 := Oom.fuse_both _ _ _ _ _ _ q2129 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2131 := Oom.fuse_neg _ _ _ _ _ _ q2130 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2126
   have q2132 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2128 (Oom.dot (Int.ofNat 1) (Oom.L c.dp) Oom.dotZ)))) _ q1945 q2131
   have q2133 := Oom.fuse_cancel _ _ _ _ _ _ q1916 q2128 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2134 := Oom.fuse_both _ _ _ _ _ _ q2133 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2135 := Oom.fuse_pos _ _ _ _ _ _ q2134 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2132)
   have q2136 := Oom.fuse_left _ _ _ _ _ _ q1924 q2128 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2137 := Oom.fuse_cancel _ _ _ _ _ _ q2136 q1931 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2138 := Oom.fuse_both _ _ _ _ _ _ q2137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2139 := Oom.fuse_neg _ _ _ _ _ _ q2138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2135
   have q2140 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1931 (Oom.dot (Int.ofNat 1) q2128 Oom.dotZ)))) _ q1944 q2139
   have q2141 := Oom.fuse_cancel _ _ _ _ _ _ q1916 q1931 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2142 := Oom.fuse_both _ _ _ _ _ _ q2141 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2143 := Oom.fuse_pos _ _ _ _ _ _ q2142 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2140)
   have q2144 := Oom.fuse_pos _ _ _ _ _ _ q1943 rfl rfl rfl true _ q2143 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 10000 (@shield_eq _) 14 (@Eq.refl Bool true)))
   have q2145 := Oom.fuse_neg _ _ _ _ _ _ q1938 rfl rfl rfl false false q2144
   have q2146 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 369)
   have q2147 := Oom.fuse_cancel _ _ _ _ _ _ q2146 q806 (Int.negSucc 1) (Int.ofNat 1) rfl
   have q2148 := Oom.fuse_both _ _ _ _ _ _ q2147 Oom.dotU (Int.negSucc 250) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q2149 := Oom.fuse_pos _ _ _ _ _ _ q2148 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1189
   have q2150 := Oom.fuse_both _ _ _ _ _ _ q1992 Oom.dotU (Int.negSucc 191) (Int.negSucc 58) (Int.negSucc 250) rfl
   have q2151 := Oom.fuse_pos _ _ _ _ _ _ q2150 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2149 q1990
   have q2152 := Oom.fuse_both _ _ _ _ _ _ q2029 Oom.dotU (Int.negSucc 132) (Int.negSucc 58) (Int.negSucc 191) rfl
   have q2153 := Oom.fuse_pos _ _ _ _ _ _ q2152 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2151 q2027
   have q2154 := Oom.fuse_both _ _ _ _ _ _ q2068 Oom.dotU (Int.negSucc 73) (Int.negSucc 58) (Int.negSucc 132) rfl
   have q2155 := Oom.fuse_pos _ _ _ _ _ _ q2154 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2153 q2066
   have q2156 := Oom.fuse_both _ _ _ _ _ _ q2109 Oom.dotU (Int.negSucc 14) (Int.negSucc 58) (Int.negSucc 73) rfl
   have q2157 := Oom.fuse_pos _ _ _ _ _ _ q2156 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2155 q2107
   have q2158 := Oom.fuse_cancel _ _ _ _ _ _ q1924 q1930 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2159 := Oom.fuse_both _ _ _ _ _ _ q2158 Oom.dotU (Int.negSucc 0) (Int.ofNat 14) (Int.negSucc 14) rfl
   have q2160 := Oom.fuse_neg _ _ _ _ _ _ q2159 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2157
   have q2161 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1934 q2145 q2160)
   have q2162 := Oom.fuse_cancel _ _ _ _ _ _ q1916 q1930 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2163 := Oom.fuse_both _ _ _ _ _ _ q2162 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) rfl
   have q2164 := Oom.fuse_pos _ _ _ _ _ _ q2163 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2161
   have q2165 := Oom.fuse_left _ _ _ _ _ _ q1924 q1930 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2166 := Oom.fuse_cancel _ _ _ _ _ _ q2165 q1925 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2167 := Oom.fuse_both _ _ _ _ _ _ q2166 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
   have q2168 := Oom.fuse_neg _ _ _ _ _ _ q2167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2164
   have q2169 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1925 (Oom.dot (Int.ofNat 1) q1930 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.pow _ _)) q2168
   have q2170 := Oom.fuse_cancel _ _ _ _ _ _ q1916 q1925 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2171 := Oom.fuse_both _ _ _ _ _ _ q2170 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) rfl
   have q2172 := Oom.fuse_pos _ _ _ _ _ _ q2171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2169)
   have q2173 := Oom.fuse_neg _ _ _ _ _ _ q1928 rfl rfl rfl false false q2172
   have q2174 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1895 (Oom.dot (Int.ofNat 1) q1925 Oom.dotZ)))) _ q1923 q2173
   let q2176 := Oom.L (Nat.clog 2 f.d)
   let q2177 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2176 (Oom.dot (Int.ofNat 1) q1895 Oom.dotZ))
   let q2179 := Oom.dot (Int.negSucc 13) Oom.dotU (Oom.dot (Int.ofNat 1) q2176 q1899)
   have q2197 := Oom.fuse_right _ _ _ _ _ _ q1940 q1895 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2198 := Oom.fuse_cancel _ _ _ _ _ _ q2197 q2176 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2199 := Oom.fuse_both _ _ _ _ _ _ q2198 Oom.dotU (Int.negSucc 13) (Int.ofNat 0) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
   have q2203 := fun (q2175 : Oom.Miss false q2177 → False)
     (q2178 : Oom.Miss true q2179 → Oom.Miss true q913 → Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q1241 → Oom.Miss true q1243 → Oom.Miss true q1244 → Oom.Miss true q1245 → Oom.Miss true q1524 → Oom.Miss true q1526 → Oom.Miss true q1527 → Oom.Miss true q1528 → False)
     (q2180 : Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU (Oom.dot (Int.ofNat 1) q1895 q1899))) (q2181 : Oom.Miss true q913) (q2182 : Oom.Miss true q678) (q2183 : Oom.Miss true q1342) (q2184 : Oom.Miss true q1087)
     (q2185 : Oom.Miss true q1483) (q2186 : Oom.Miss true q1241) (q2187 : Oom.Miss true q1243) (q2188 : Oom.Miss true q1244) (q2189 : Oom.Miss true q1245) (q2190 : Oom.Miss true q1524) (q2191 : Oom.Miss true q1526)
     (q2192 : Oom.Miss true q1527) (q2193 : Oom.Miss true q1528) => have q2195 := (fun (q2194 : Oom.Miss false q2177) => q2175 q2194 :); have q2202 := (fun (q2196 : Oom.Holds false q2177) => have q2200 := (Oom.fuse_pos _ _ _ _ _ _ q2199
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2180 q2196 :); (q2178 q2200 q2181 q2182 q2183 q2184 q2185 q2186 q2187 q2188 q2189 q2190 q2191 q2192 q2193 :) :); (Oom.pivot _ _ q2195 q2202 :)
   have q2204 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (@Focus.d_top c f))
   let q2206 := c.s ^ shield 104
   let q2207 := Nat.clog 2 q2206
   let q2208 := Oom.L q2207
   let q2209 := Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q2208 (Oom.dot (Int.ofNat 1) q1032 Oom.dotZ))
   let q2211 := Oom.dot (Int.negSucc 13) Oom.dotU (Oom.dot (Int.ofNat 1) q2208 q1899)
   have q2229 := Oom.fuse_cancel _ _ _ _ _ _ q1939 q1032 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2230 := Oom.fuse_cancel _ _ _ _ _ _ q2229 q2208 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2231 := Oom.fuse_both _ _ _ _ _ _ q2230 Oom.dotU (Int.negSucc 13) (Int.ofNat 7) (Int.negSucc 6) rfl
   have q2235 := fun (q2205 : Oom.Miss false q2209 → False)
     (q2210 : Oom.Miss true q2179 → Oom.Miss true q2211 → Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q1241 → Oom.Miss true q1243 → Oom.Miss true q1244 → Oom.Miss true q1245 → Oom.Miss true q1524 → Oom.Miss true q1526 → Oom.Miss true q1527 → Oom.Miss true q1528 → False)
     (q2212 : Oom.Miss true q2179) (q2213 : Oom.Miss true q913) (q2214 : Oom.Miss true q678) (q2215 : Oom.Miss true q1342) (q2216 : Oom.Miss true q1087) (q2217 : Oom.Miss true q1483) (q2218 : Oom.Miss true q1241)
     (q2219 : Oom.Miss true q1243) (q2220 : Oom.Miss true q1244) (q2221 : Oom.Miss true q1245) (q2222 : Oom.Miss true q1524) (q2223 : Oom.Miss true q1526) (q2224 : Oom.Miss true q1527) (q2225 : Oom.Miss true q1528) => have q2227 := (fun
     (q2226 : Oom.Miss false q2209) => q2205 q2226 :); have q2234 := (fun (q2228 : Oom.Holds false q2209) => have q2232 := (Oom.fuse_pos _ _ _ _ _ _ q2231 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2213 q2228 :);
     (q2210 q2212 q2232 q2214 q2215 q2216 q2217 q2218 q2219 q2220 q2221 q2222 q2223 q2224 q2225 :) :); (Oom.pivot _ _ q2227 q2234 :)
   have q2236 := Oom.fuse_right _ _ _ _ _ _ q44 q1032 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q2237 := Oom.L (Nat.clog 2 c.s * shield 104)
   have q2238 := Oom.fuse_left _ _ _ _ _ _ q2236 q2237 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2239 := Oom.fuse_cancel _ _ _ _ _ _ q2238 q2208 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2240 := Oom.fuse_both _ _ _ _ _ _ q2239 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
   have q2244 := fun (q2241 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2237 (Oom.dot (Int.ofNat 1) (Oom.L (shield 104)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 c.s)) Oom.dotZ))))) (q2242 : Oom.Miss false
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2237 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2237 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q2241) q2242
   have q2245 := Oom.fuse_left _ _ _ _ _ _ q2236 (Oom.L (Nat.clog 2 c.s)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2246 := Oom.fuse_left _ _ _ _ _ _ q2245 (Oom.L (shield 104)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2247 := Oom.fuse_cancel _ _ _ _ _ _ q2246 q2237 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2248 := Oom.fuse_both _ _ _ _ _ _ q2247 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
   have q2249 := Oom.fuse_left _ _ _ _ _ _ q50 q1032 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2250 := Oom.fuse_left _ _ _ _ _ _ q2249 (Oom.L (Nat.clog 2 c.s)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2251 := Oom.fuse_cancel _ _ _ _ _ _ q2250 (Oom.L (shield 104)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2252 := Oom.fuse_both _ _ _ _ _ _ q2251 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2253 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.s_eq c)))
   have q2254 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.S))
   have q2255 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q761)) (Oom.dot (Int.ofNat 1) q1032 Oom.dotZ))) q2254
   have q2256 := Oom.fuse_cancel _ _ _ _ _ _ q50 q1032 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2257 := Oom.fuse_cancel _ _ _ _ _ _ q2256 (Oom.L (Nat.clog 2 q761)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2258 := Oom.fuse_both _ _ _ _ _ _ q2257 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2259 := Oom.fuse_pos _ _ _ _ _ _ q2258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2255
   have q2260 := Oom.fuse_left _ _ _ _ _ _ q2236 (Oom.L (Nat.clog 2 q761)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2261 := Oom.fuse_cancel _ _ _ _ _ _ q2260 (Oom.L (Nat.clog 2 c.s)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2262 := Oom.fuse_both _ _ _ _ _ _ q2261 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2263 := Oom.fuse_neg _ _ _ _ _ _ q2262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2259
   have q2264 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.s)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q761)) Oom.dotZ)))) _ q2253 q2263
   have q2265 := Oom.fuse_cancel _ _ _ _ _ _ q2256 (Oom.L (Nat.clog 2 c.s)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2266 := Oom.fuse_both _ _ _ _ _ _ q2265 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2267 := Oom.fuse_pos _ _ _ _ _ _ q2266 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2264)
   have q2268 := Oom.fuse_pos _ _ _ _ _ _ q2252 rfl rfl rfl true _ q2267 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 104 (@shield_eq _) 7 (@Eq.refl Bool true)))
   have q2269 := Oom.fuse_neg _ _ _ _ _ _ q2248 rfl rfl rfl false false q2268
   have q2270 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 303)
   have q2271 := Oom.fuse_cancel _ _ _ _ _ _ q2270 q806 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2272 := Oom.fuse_both _ _ _ _ _ _ q2271 Oom.dotU (Int.negSucc 243) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q2273 := Oom.fuse_pos _ _ _ _ _ _ q2272 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1189
   have q2274 := Oom.fuse_both _ _ _ _ _ _ q2017 Oom.dotU (Int.negSucc 184) (Int.negSucc 58) (Int.negSucc 243) rfl
   have q2275 := Oom.fuse_pos _ _ _ _ _ _ q2274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2273 q1990
   have q2276 := Oom.fuse_both _ _ _ _ _ _ q2056 Oom.dotU (Int.negSucc 125) (Int.negSucc 58) (Int.negSucc 184) rfl
   have q2277 := Oom.fuse_pos _ _ _ _ _ _ q2276 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2275 q2027
   have q2278 := Oom.fuse_both _ _ _ _ _ _ q2097 Oom.dotU (Int.negSucc 66) (Int.negSucc 58) (Int.negSucc 125) rfl
   have q2279 := Oom.fuse_pos _ _ _ _ _ _ q2278 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2277 q2066
   have q2280 := Oom.fuse_right _ _ _ _ _ _ q50 q1004 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2281 := Oom.fuse_cancel _ _ _ _ _ _ q2280 q1032 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2282 := Oom.fuse_both _ _ _ _ _ _ q2281 Oom.dotU (Int.negSucc 7) (Int.negSucc 58) (Int.negSucc 66) rfl
   have q2283 := Oom.fuse_pos _ _ _ _ _ _ q2282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2279 q2107
   have q2284 := Oom.fuse_cancel _ _ _ _ _ _ q2236 q2237 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2285 := Oom.fuse_both _ _ _ _ _ _ q2284 Oom.dotU (Int.negSucc 0) (Int.ofNat 7) (Int.negSucc 7) rfl
   have q2286 := Oom.fuse_neg _ _ _ _ _ _ q2285 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2283
   have q2287 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2244 q2269 q2286)
   have q2288 := Oom.fuse_cancel _ _ _ _ _ _ q2256 q2237 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2289 := Oom.fuse_both _ _ _ _ _ _ q2288 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
   have q2290 := Oom.fuse_pos _ _ _ _ _ _ q2289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2287
   have q2291 := Oom.fuse_neg _ _ _ _ _ _ q2240 rfl rfl rfl false false q2290
   have q2292 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2208 (Oom.dot (Int.ofNat 1) q2237 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q2207 _ (@Oom.C.pow _ _)) q2291
   let q2294 := Oom.L (Nat.clog 2 f.d + q2207)
   let q2311 := Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q2294 q1896)
   have q2316 := Oom.fuse_right _ _ _ _ _ _ q1499 q806 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2317 := Oom.fuse_right _ _ _ _ _ _ q2316 q1032 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2318 := Oom.fuse_left _ _ _ _ _ _ q2317 q1082 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2319 := Oom.fuse_left _ _ _ _ _ _ q2318 q1237 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2320 := Oom.fuse_cancel _ _ _ _ _ _ q2319 q2294 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2321 := Oom.fuse_both _ _ _ _ _ _ q2320 Oom.dotU (Int.ofNat 7) (Int.ofNat 15) (Int.ofNat 22) rfl
   have q2323 := Oom.fuse_left _ _ _ _ _ _ q2319 q1521 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2324 := Oom.fuse_cancel _ _ _ _ _ _ q2323 q2294 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2325 := Oom.fuse_both _ _ _ _ _ _ q2324 Oom.dotU (Int.ofNat 6) (Int.ofNat 15) (Int.ofNat 21) (@Eq.refl ℤ (Int.ofNat 21))
   have q2329 := fun (q2293 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2294 (Oom.dot (Int.ofNat 1) q2176 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2294 (Oom.dot
     (Int.ofNat 1) q2208 Oom.dotZ))) → False) (q2295 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q1241 → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
     (Int.ofNat 1) q2294 q1240)) → Oom.Miss true q1244 → Oom.Miss true q1245 → Oom.Miss true q1524 → Oom.Miss true q1526 → Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q2294 q1525)) → Oom.Miss true q1528 → False)
     (q2296 : Oom.Miss true q2179) (q2297 : Oom.Miss true q2211) (q2298 : Oom.Miss true q678) (q2299 : Oom.Miss true q1342) (q2300 : Oom.Miss true q1087) (q2301 : Oom.Miss true q1483) (q2302 : Oom.Miss true q1241)
     (q2303 : Oom.Miss true q1243) (q2304 : Oom.Miss true q1244) (q2305 : Oom.Miss true q1245) (q2306 : Oom.Miss true q1524) (q2307 : Oom.Miss true q1526) (q2308 : Oom.Miss true q1527) (q2309 : Oom.Miss true q1528) => have q2314 := (fun
     (q2310 : Oom.Miss false q2311) => have q2312 := (Oom.fuse_neg (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2294 (Oom.dot (Int.ofNat 1) q2176 Oom.dotZ))) q2311 q2179
     (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q1896 _ (@Oom.fuse_left _ _ _ _ q1896 q1899 q1924 q2176 _ _ (@Eq.refl ℤ (Int.ofNat 1))) q2294 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
     (Int.negSucc 13))) rfl rfl rfl false false q2296 q2310 :); have q2313 := (Oom.fuse_neg (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2294 (Oom.dot
     (Int.ofNat 1) q2208 Oom.dotZ))) q2311 q2211 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q1896 _ (@Oom.fuse_left _ _ _ _ q1896 q1899 q1924 q2208 _ _ (@Eq.refl ℤ (Int.ofNat 1))) q2294 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
     (@Eq.refl ℤ (Int.negSucc 13))) rfl rfl rfl false false q2297 q2310 :); (q2293 q2312 q2313 :) :); have q2328 := (fun (q2315 : Oom.Holds false q2311) => have q2322 := (Oom.fuse_pos _ _ _ _ _ _ q2321 rfl rfl rfl true _ q2303 q2315 :);
     have q2326 := (Oom.fuse_pos _ _ _ _ _ _ q2325 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2308 q2315 :); (q2295 q2298 q2299 q2300 q2301 q2302 q2322 q2304 q2305 q2306 q2307 q2326 q2309 :) :);
     (Oom.pivot _ _ q2314 q2328 :)
   have q2330 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 f.d + q2207))
   let q2332 := Nat.clog 2 f.w
   let q2333 := Oom.L q2332
   let q2334 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2333 (Oom.dot (Int.ofNat 1) q2294 Oom.dotZ))
   let q2336 := Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.ofNat 1) q2333 q1240)
   let q2337 := Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q2333 q1525)
   have q2353 := Oom.fuse_right _ _ _ _ _ _ q1501 q2294 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2354 := Oom.fuse_cancel _ _ _ _ _ _ q2353 q2333 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2355 := Oom.fuse_both _ _ _ _ _ _ q2354 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
   have q2357 := Oom.fuse_left _ _ _ _ _ _ q1501 q1521 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2358 := Oom.fuse_right _ _ _ _ _ _ q2357 q2294 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2359 := Oom.fuse_cancel _ _ _ _ _ _ q2358 q2333 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2360 := Oom.fuse_both _ _ _ _ _ _ q2359 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
   have q2364 := fun (q2331 : Oom.Miss false q2334 → False)
     (q2335 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q1241 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true q1245 → Oom.Miss true q1524 → Oom.Miss true q1526 → Oom.Miss true q2337 → Oom.Miss true q1528 → False)
     (q2338 : Oom.Miss true q678) (q2339 : Oom.Miss true q1342) (q2340 : Oom.Miss true q1087) (q2341 : Oom.Miss true q1483) (q2342 : Oom.Miss true q1241) (q2343 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
     (Int.ofNat 1) q2294 q1240))) (q2344 : Oom.Miss true q1244) (q2345 : Oom.Miss true q1245) (q2346 : Oom.Miss true q1524) (q2347 : Oom.Miss true q1526) (q2348 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot
     (Int.ofNat 1) q2294 q1525))) (q2349 : Oom.Miss true q1528) => have q2351 := (fun (q2350 : Oom.Miss false q2334) => q2331 q2350 :); have q2363 := (fun (q2352 : Oom.Holds false q2334) => have q2356 := (Oom.fuse_pos _ _ _ _ _ _ q2355
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2343 q2352 :); have q2361 := (Oom.fuse_pos _ _ _ _ _ _ q2360 rfl rfl rfl true _ q2348 q2352 :);
     (q2335 q2338 q2339 q2340 q2341 q2342 q2356 q2344 q2345 q2346 q2347 q2361 q2349 :) :); (Oom.pivot _ _ q2351 q2363 :)
   have q2365 := Oom.Laws.L_leRow _ _ (@Oom.Push.cLog _ _ (@Oom.eq_le _ _ (@Focus.w_eq c f)))
   have q2366 := Oom.fuse_right _ _ _ _ _ _ q44 q2294 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q2367 := f.d * q2206
   have q2368 := Oom.fuse_left _ _ _ _ _ _ q2366 (Oom.L (Nat.clog 2 q2367)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2369 := Oom.fuse_cancel _ _ _ _ _ _ q2368 q2333 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2370 := Oom.fuse_both _ _ _ _ _ _ q2369 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2371 := Oom.fuse_cancel _ _ _ _ _ _ q50 q2294 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2372 := Oom.fuse_cancel _ _ _ _ _ _ q2371 (Oom.L (Nat.clog 2 q2367)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2373 := Oom.fuse_both _ _ _ _ _ _ q2372 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2374 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q2367)) (Oom.dot (Int.ofNat 1) q2294 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ q2206))
   have q2375 := Oom.fuse_pos _ _ _ _ _ _ q2373 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2374
   have q2376 := Oom.fuse_neg _ _ _ _ _ _ q2370 rfl rfl rfl false false q2375
   have q2377 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2333 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q2367)) Oom.dotZ)))) _ q2365 q2376
   let q2379 := Nat.clog 2 (c.r0 ^ shield 1000)
   let q2380 := Oom.L q2379
   let q2381 := Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) q2380 (Oom.dot (Int.ofNat 1) q947 Oom.dotZ))
   have q2398 := Oom.fuse_right _ _ _ _ _ _ q1499 q947 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2399 := Oom.fuse_left _ _ _ _ _ _ q2398 q1082 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2400 := Oom.fuse_left _ _ _ _ _ _ q2399 q1237 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2401 := Oom.fuse_left _ _ _ _ _ _ q2400 q1521 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2402 := Oom.fuse_cancel _ _ _ _ _ _ q2401 q2380 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2403 := Oom.fuse_both _ _ _ _ _ _ q2402 Oom.dotU (Int.ofNat 6) (Int.ofNat 10) (Int.ofNat 16) rfl
   have q2407 := fun (q2378 : Oom.Miss false q2381 → False)
     (q2382 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q1241 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true q1245 → Oom.Miss true q1524 → Oom.Miss true q1526 → Oom.Miss true q2337 → Oom.Miss true
     (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q2380 q1525)) → False) (q2383 : Oom.Miss true q678) (q2384 : Oom.Miss true q1342) (q2385 : Oom.Miss true q1087) (q2386 : Oom.Miss true q1483) (q2387 : Oom.Miss true q1241)
     (q2388 : Oom.Miss true q2336) (q2389 : Oom.Miss true q1244) (q2390 : Oom.Miss true q1245) (q2391 : Oom.Miss true q1524) (q2392 : Oom.Miss true q1526) (q2393 : Oom.Miss true q2337) (q2394 : Oom.Miss true q1528) => have q2396 := (fun
     (q2395 : Oom.Miss false q2381) => q2378 q2395 :); have q2406 := (fun (q2397 : Oom.Holds false q2381) => have q2404 := (Oom.fuse_pos _ _ _ _ _ _ q2403 rfl rfl rfl true _ q2394 q2397 :);
     (q2382 q2383 q2384 q2385 q2386 q2387 q2388 q2389 q2390 q2391 q2392 q2393 q2404 :) :); (Oom.pivot _ _ q2396 q2406 :)
   have q2408 := Oom.fuse_right _ _ _ _ _ _ q44 q947 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q2409 := Oom.L (Nat.clog 2 c.r0 * shield 1000)
   have q2410 := Oom.fuse_left _ _ _ _ _ _ q2408 q2409 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2411 := Oom.fuse_cancel _ _ _ _ _ _ q2410 q2380 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2412 := Oom.fuse_both _ _ _ _ _ _ q2411 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
   have q2416 := fun (q2413 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2409 (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 c.r0)) Oom.dotZ))))) (q2414 : Oom.Miss false
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2409 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2409 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q2413) q2414
   have q2417 := Oom.fuse_left _ _ _ _ _ _ q2408 (Oom.L (Nat.clog 2 c.r0)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2418 := Oom.fuse_left _ _ _ _ _ _ q2417 (Oom.L (shield 1000)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2419 := Oom.fuse_cancel _ _ _ _ _ _ q2418 q2409 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2420 := Oom.fuse_both _ _ _ _ _ _ q2419 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
   have q2421 := Oom.fuse_left _ _ _ _ _ _ q50 q947 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2422 := Oom.fuse_left _ _ _ _ _ _ q2421 (Oom.L (Nat.clog 2 c.r0)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2423 := Oom.fuse_cancel _ _ _ _ _ _ q2422 (Oom.L (shield 1000)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2424 := Oom.fuse_both _ _ _ _ _ _ q2423 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2425 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
   have q2426 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.R0))
   have q2427 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (2 ^ c.R0))) (Oom.dot (Int.ofNat 1) q947 Oom.dotZ))) q2426
   have q2428 := Oom.fuse_cancel _ _ _ _ _ _ q50 q947 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2429 := Oom.fuse_cancel _ _ _ _ _ _ q2428 (Oom.L (Nat.clog 2 (2 ^ c.R0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2430 := Oom.fuse_both _ _ _ _ _ _ q2429 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2431 := Oom.fuse_pos _ _ _ _ _ _ q2430 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2427
   have q2432 := Oom.fuse_left _ _ _ _ _ _ q2408 (Oom.L (Nat.clog 2 (2 ^ c.R0))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2433 := Oom.fuse_cancel _ _ _ _ _ _ q2432 (Oom.L (Nat.clog 2 c.r0)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2434 := Oom.fuse_both _ _ _ _ _ _ q2433 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2435 := Oom.fuse_neg _ _ _ _ _ _ q2434 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2431
   have q2436 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.r0)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (2 ^ c.R0))) Oom.dotZ)))) _
     (Oom.Laws.L_leRow _ _ q2425) q2435
   have q2437 := Oom.fuse_cancel _ _ _ _ _ _ q2428 (Oom.L (Nat.clog 2 c.r0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2438 := Oom.fuse_both _ _ _ _ _ _ q2437 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2439 := Oom.fuse_pos _ _ _ _ _ _ q2438 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2436)
   have q2440 := Oom.fuse_pos _ _ _ _ _ _ q2424 rfl rfl rfl true _ q2439 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1000 (@shield_eq _) 10 (@Eq.refl Bool true)))
   have q2441 := Oom.fuse_neg _ _ _ _ _ _ q2420 rfl rfl rfl false false q2440
   have q2442 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 129)
   have q2443 := Oom.fuse_cancel _ _ _ _ _ _ q2442 q806 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2444 := Oom.fuse_both _ _ _ _ _ _ q2443 Oom.dotU (Int.negSucc 69) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q2445 := Oom.fuse_pos _ _ _ _ _ _ q2444 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1189
   have q2446 := Oom.fuse_both _ _ _ _ _ _ q2017 Oom.dotU (Int.negSucc 10) (Int.negSucc 58) (Int.negSucc 69) rfl
   have q2447 := Oom.fuse_pos _ _ _ _ _ _ q2446 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2445 q1990
   have q2448 := Oom.fuse_cancel _ _ _ _ _ _ q2408 q2409 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2449 := Oom.fuse_both _ _ _ _ _ _ q2448 Oom.dotU (Int.negSucc 0) (Int.ofNat 10) (Int.negSucc 10) rfl
   have q2450 := Oom.fuse_neg _ _ _ _ _ _ q2449 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2447
   have q2451 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2416 q2441 q2450)
   have q2452 := Oom.fuse_cancel _ _ _ _ _ _ q2428 q2409 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2453 := Oom.fuse_both _ _ _ _ _ _ q2452 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) rfl
   have q2454 := Oom.fuse_pos _ _ _ _ _ _ q2453 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2451
   have q2455 := Oom.fuse_neg _ _ _ _ _ _ q2412 rfl rfl rfl false false q2454
   have q2456 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2380 (Oom.dot (Int.ofNat 1) q2409 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q2379 _ (@Oom.C.pow _ _)) q2455
   let q2458 := Oom.L (q2332 + q2379)
   let q2459 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q2458 q1525)
   have q2477 := Oom.fuse_right _ _ _ _ _ _ q50 (Oom.V q9) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2478 := Oom.fuse_right _ _ _ _ _ _ q2477 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q2479 := Oom.fuse_right _ _ _ _ _ _ q2478 q674 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2480 := Oom.fuse_right _ _ _ _ _ _ q2479 q1082 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2481 := Oom.fuse_right _ _ _ _ _ _ q2480 q1237 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2482 := Oom.fuse_right _ _ _ _ _ _ q2481 q1521 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2483 := Oom.fuse_left _ _ _ _ _ _ q2482 q2333 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2484 := Oom.fuse_cancel _ _ _ _ _ _ q2483 q2458 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2485 := Oom.fuse_both _ _ _ _ _ _ q2484 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 6) rfl
   have q2487 := Oom.fuse_left _ _ _ _ _ _ q2482 q2380 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2488 := Oom.fuse_cancel _ _ _ _ _ _ q2487 q2458 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2489 := Oom.fuse_both _ _ _ _ _ _ q2488 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
   have q2492 := fun (q2457 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q1241 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true q1245 → Oom.Miss true q1524 → Oom.Miss true q2459 → Oom.Miss true q1526 → False)
     (q2460 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2458 (Oom.dot (Int.ofNat 1) q2333 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2458 (Oom.dot
     (Int.ofNat 1) q2380 Oom.dotZ))) → False) (q2461 : Oom.Miss true q678) (q2462 : Oom.Miss true q1342) (q2463 : Oom.Miss true q1087) (q2464 : Oom.Miss true q1483) (q2465 : Oom.Miss true q1241) (q2466 : Oom.Miss true q2336)
     (q2467 : Oom.Miss true q1244) (q2468 : Oom.Miss true q1245) (q2469 : Oom.Miss true q1524) (q2470 : Oom.Miss true q1526) (q2471 : Oom.Miss true q2337) (q2472 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot
     (Int.ofNat 1) q2380 q1525))) => have q2475 := (fun (q2473 : Oom.Miss true q2459) => q2457 q2461 q2462 q2463 q2464 q2465 q2466 q2467 q2468 q2469 q2473 q2470 :); have q2491 := (fun (q2476 : Oom.Holds true q2459) =>
     have q2486 := (Oom.fuse_pos _ _ _ _ _ _ q2485 rfl rfl rfl false _ q2471 q2476 :); have q2490 := (Oom.fuse_pos _ _ _ _ _ _ q2489 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2472 q2476 :);
     (q2460 q2486 q2490 :) :); (Oom.pivot _ _ q2475 q2491 :)
   let q2494 := Oom.L (Nat.clog 2 (spool f))
   let q2495 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2494 (Oom.dot (Int.ofNat 1) q2458 Oom.dotZ))
   let q2497 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q2494 q1525)
   have q2512 := Oom.fuse_right _ _ _ _ _ _ q2357 q2458 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2513 := Oom.fuse_cancel _ _ _ _ _ _ q2512 q2494 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2514 := Oom.fuse_both _ _ _ _ _ _ q2513 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q2518 := fun (q2493 : Oom.Miss false q2495 → False)
     (q2496 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q1241 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true q1245 → Oom.Miss true q1524 → Oom.Miss true q2497 → Oom.Miss true q1526 → False)
     (q2498 : Oom.Miss true q678) (q2499 : Oom.Miss true q1342) (q2500 : Oom.Miss true q1087) (q2501 : Oom.Miss true q1483) (q2502 : Oom.Miss true q1241) (q2503 : Oom.Miss true q2336) (q2504 : Oom.Miss true q1244)
     (q2505 : Oom.Miss true q1245) (q2506 : Oom.Miss true q1524) (q2507 : Oom.Miss true q2459) (q2508 : Oom.Miss true q1526) => have q2510 := (fun (q2509 : Oom.Miss false q2495) => q2493 q2509 :); have q2517 := (fun
     (q2511 : Oom.Holds false q2495) => have q2515 := (Oom.fuse_pos _ _ _ _ _ _ q2514 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2507 q2511 :);
     (q2496 q2498 q2499 q2500 q2501 q2502 q2503 q2504 q2505 q2506 q2515 q2508 :) :); (Oom.pivot _ _ q2510 q2517 :)
   have q2519 := Oom.fuse_right _ _ _ _ _ _ q44 q2458 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2520 := Oom.fuse_left _ _ _ _ _ _ q2519 (Oom.L (Nat.clog 2 (f.w * c.r0 ^ shield 1000))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2521 := Oom.fuse_cancel _ _ _ _ _ _ q2520 q2494 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2522 := Oom.fuse_both _ _ _ _ _ _ q2521 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2523 := Oom.fuse_cancel _ _ _ _ _ _ q50 q2458 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2524 := Oom.fuse_cancel _ _ _ _ _ _ q2523 (Oom.L (Nat.clog 2 (f.w * c.r0 ^ shield 1000))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2525 := Oom.fuse_both _ _ _ _ _ _ q2524 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2526 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (f.w * c.r0 ^ shield 1000))) (Oom.dot (Int.ofNat 1) q2458 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ _))
   have q2527 := Oom.fuse_pos _ _ _ _ _ _ q2525 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2526
   have q2528 := Oom.fuse_neg _ _ _ _ _ _ q2522 rfl rfl rfl false false q2527
   have q2529 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2494 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (f.w * c.r0 ^ shield 1000))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
     (@Oom.Push.cLog _ _ (@Oom.eq_le _ _ rfl))) q2528
   let q2532 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) q1240)
   have q2548 := Oom.fuse_cancel _ _ _ _ _ _ q1501 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2549 := Oom.fuse_both _ _ _ _ _ _ q2548 Oom.dotU (Int.ofNat 5) (Int.negSucc 0) (Int.ofNat 4) rfl
   have q2551 := Oom.fuse_cancel _ _ _ _ _ _ q2357 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2552 := Oom.fuse_both _ _ _ _ _ _ q2551 Oom.dotU (Int.ofNat 5) (Int.negSucc 0) (Int.ofNat 4) rfl
   have q2556 := fun (q2530 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ)) → False)
     (q2531 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q2532 → Oom.Miss true q1241 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true q1245 → Oom.Miss true q1524 → Oom.Miss true q2497 → Oom.Miss true
     (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) q1525)) → False) (q2533 : Oom.Miss true q678) (q2534 : Oom.Miss true q1342) (q2535 : Oom.Miss true q1087) (q2536 : Oom.Miss true q1483)
     (q2537 : Oom.Miss true q1241) (q2538 : Oom.Miss true q2336) (q2539 : Oom.Miss true q1244) (q2540 : Oom.Miss true q1245) (q2541 : Oom.Miss true q1524) (q2542 : Oom.Miss true q2497) (q2543 : Oom.Miss true q1526) => have q2545 := (fun
     (q2544 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) => q2530 q2544 :); have q2547 := (Oom.weaken true true (Int.ofNat 4) (Int.ofNat 6) q1240 rfl q2537 :);
     have q2555 := (fun (q2546 : Oom.Holds false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) => have q2550 := (Oom.fuse_pos _ _ _ _ _ _ q2549 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q2547 q2546 :); have q2553 := (Oom.fuse_pos _ _ _ _ _ _ q2552 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2543 q2546 :);
     (q2531 q2533 q2534 q2535 q2536 q2550 q2537 q2538 q2539 q2540 q2541 q2542 q2553 :) :); (Oom.pivot _ _ q2545 q2555 :)
   have q2557 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
   have q2558 := Oom.fuse_left _ _ _ _ _ _ q44 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2559 := Oom.fuse_cancel _ _ _ _ _ _ q2558 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2560 := Oom.fuse_both _ _ _ _ _ _ q2559 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2561 := Oom.fuse_cancel _ _ _ _ _ _ q50 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2562 := Oom.fuse_both _ _ _ _ _ _ q2561 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q2563 := Oom.fuse_pos _ _ _ _ _ _ q2562 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q2564 := Oom.fuse_neg _ _ _ _ _ _ q2560 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2563
   have q2565 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q2557)) q2564
   let q2567 := max (Nat.clog 2 (spool f)) (Nat.clog 2 1)
   let q2568 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2567) q1525)
   have q2586 := Oom.fuse_left _ _ _ _ _ _ q2482 q2494 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2587 := Oom.fuse_cancel _ _ _ _ _ _ q2586 (Oom.L q2567) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2588 := Oom.fuse_both _ _ _ _ _ _ q2587 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q2590 := Oom.fuse_left _ _ _ _ _ _ q2482 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2591 := Oom.fuse_cancel _ _ _ _ _ _ q2590 (Oom.L q2567) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2592 := Oom.fuse_both _ _ _ _ _ _ q2591 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q2595 := fun (q2566 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q2532 → Oom.Miss true q1241 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true q1245 → Oom.Miss true q2568 → Oom.Miss true q1524 → False)
     (q2569 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2567) (Oom.dot (Int.ofNat 1) q2494 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2567) (Oom.dot
     (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) → False) (q2570 : Oom.Miss true q678) (q2571 : Oom.Miss true q1342) (q2572 : Oom.Miss true q1087) (q2573 : Oom.Miss true q1483) (q2574 : Oom.Miss true q2532)
     (q2575 : Oom.Miss true q1241) (q2576 : Oom.Miss true q2336) (q2577 : Oom.Miss true q1244) (q2578 : Oom.Miss true q1245) (q2579 : Oom.Miss true q1524) (q2580 : Oom.Miss true q2497) (q2581 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) q1525))) => have q2584 := (fun (q2582 : Oom.Miss true q2568) => q2566 q2570 q2571 q2572 q2573 q2574 q2575 q2576 q2577 q2578 q2582 q2579 :); have q2594 := (fun
     (q2585 : Oom.Holds true q2568) => have q2589 := (Oom.fuse_pos _ _ _ _ _ _ q2588 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2580 q2585 :); have q2593 := (Oom.fuse_pos _ _ _ _ _ _ q2592 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2581 q2585 :); (q2569 q2589 q2593 :) :); (Oom.pivot _ _ q2584 q2594 :)
   let q2597 := Oom.L (q2567 + 1)
   let q2598 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2597 q1525)
   have q2615 := Oom.fuse_left _ _ _ _ _ _ q2482 (Oom.L q2567) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2616 := Oom.fuse_cancel _ _ _ _ _ _ q2615 q2597 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2617 := Oom.fuse_both _ _ _ _ _ _ q2616 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q2619 := Oom.fuse_left _ _ _ _ _ _ q2481 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2620 := Oom.fuse_right _ _ _ _ _ _ q2619 q1521 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2621 := Oom.fuse_cancel _ _ _ _ _ _ q2620 q2597 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2622 := Oom.fuse_both _ _ _ _ _ _ q2621 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q2625 := fun (q2596 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q2532 → Oom.Miss true q1241 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true q1245 → Oom.Miss true q2598 → False)
     (q2599 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2597 (Oom.dot (Int.ofNat 1) (Oom.L q2567) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2597 (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q2600 : Oom.Miss true q678) (q2601 : Oom.Miss true q1342) (q2602 : Oom.Miss true q1087) (q2603 : Oom.Miss true q1483) (q2604 : Oom.Miss true q2532) (q2605 : Oom.Miss true q1241)
     (q2606 : Oom.Miss true q2336) (q2607 : Oom.Miss true q1244) (q2608 : Oom.Miss true q1245) (q2609 : Oom.Miss true q2568) (q2610 : Oom.Miss true q1524) => have q2613 := (fun (q2611 : Oom.Miss true q2598) =>
     q2596 q2600 q2601 q2602 q2603 q2604 q2605 q2606 q2607 q2608 q2611 :); have q2624 := (fun (q2614 : Oom.Holds true q2598) => have q2618 := (Oom.fuse_pos _ _ _ _ _ _ q2617 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q2609 q2614 :); have q2623 := (Oom.fuse_pos _ _ _ _ _ _ q2622 rfl rfl rfl false _ q2610 q2614 :); (q2599 q2618 q2623 :) :); (Oom.pivot _ _ q2613 q2624 :)
   let q2627 := spool f + 1
   let q2628 := Oom.L (width (Fin q2627))
   let q2629 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2628 (Oom.dot (Int.ofNat 1) q2597 Oom.dotZ))
   have q2644 := Oom.fuse_right _ _ _ _ _ _ q2357 q2597 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2645 := Oom.fuse_cancel _ _ _ _ _ _ q2644 q2628 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2646 := Oom.fuse_both _ _ _ _ _ _ q2645 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2650 := fun (q2626 : Oom.Miss false q2629 → False)
     (q2630 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q2532 → Oom.Miss true q1241 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true q1245 → Oom.Miss true (Oom.dot
     (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2628 q1525)) → False) (q2631 : Oom.Miss true q678) (q2632 : Oom.Miss true q1342) (q2633 : Oom.Miss true q1087) (q2634 : Oom.Miss true q1483) (q2635 : Oom.Miss true q2532)
     (q2636 : Oom.Miss true q1241) (q2637 : Oom.Miss true q2336) (q2638 : Oom.Miss true q1244) (q2639 : Oom.Miss true q1245) (q2640 : Oom.Miss true q2598) => have q2642 := (fun (q2641 : Oom.Miss false q2629) => q2626 q2641 :);
     have q2649 := (fun (q2643 : Oom.Holds false q2629) => have q2647 := (Oom.fuse_pos _ _ _ _ _ _ q2646 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2640 q2643 :);
     (q2630 q2631 q2632 q2633 q2634 q2635 q2636 q2637 q2638 q2639 q2647 :) :); (Oom.pivot _ _ q2642 q2649 :)
   have q2651 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin q2627))
   have q2652 := Oom.fuse_right _ _ _ _ _ _ q44 q2597 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2653 := Oom.fuse_left _ _ _ _ _ _ q2652 (Oom.L (Nat.clog 2 q2627)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2654 := Oom.fuse_cancel _ _ _ _ _ _ q2653 q2628 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2655 := Oom.fuse_both _ _ _ _ _ _ q2654 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2656 := Oom.fuse_cancel _ _ _ _ _ _ q50 q2597 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2657 := Oom.fuse_cancel _ _ _ _ _ _ q2656 (Oom.L (Nat.clog 2 q2627)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2658 := Oom.fuse_both _ _ _ _ _ _ q2657 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2659 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q2627)) (Oom.dot (Int.ofNat 1) q2597 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _))
   have q2660 := Oom.fuse_pos _ _ _ _ _ _ q2658 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2659
   have q2661 := Oom.fuse_neg _ _ _ _ _ _ q2655 rfl rfl rfl false false q2660
   have q2662 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2628 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q2627)) Oom.dotZ)))) _ q2651 q2661
   let q2664 := Oom.L (q1520 * width (Fin q2627))
   let q2665 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2664 q1240)
   have q2681 := Oom.fuse_left _ _ _ _ _ _ q2481 q1521 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2682 := Oom.fuse_left _ _ _ _ _ _ q2681 q2628 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2683 := Oom.fuse_cancel _ _ _ _ _ _ q2682 q2664 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2684 := Oom.fuse_both _ _ _ _ _ _ q2683 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2687 := Oom.fuse_cancel _ _ _ _ _ _ q2481 q2664 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2688 := Oom.fuse_both _ _ _ _ _ _ q2687 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.ofNat 3) rfl
   have q2691 := fun (q2663 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q2532 → Oom.Miss true q2665 → Oom.Miss true q1241 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true q1245 → False)
     (q2666 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2664 (Oom.dot (Int.ofNat 1) q2628 (Oom.dot (Int.ofNat 1) q1521 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2664 Oom.dotZ)) → False) (q2667 : Oom.Miss true q678) (q2668 : Oom.Miss true q1342) (q2669 : Oom.Miss true q1087) (q2670 : Oom.Miss true q1483) (q2671 : Oom.Miss true q2532) (q2672 : Oom.Miss true q1241)
     (q2673 : Oom.Miss true q2336) (q2674 : Oom.Miss true q1244) (q2675 : Oom.Miss true q1245) (q2676 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2628 q1525))) => have q2679 := (fun
     (q2677 : Oom.Miss true q2665) => q2663 q2667 q2668 q2669 q2670 q2671 q2677 q2672 q2673 q2674 q2675 :); have q2686 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 6) q1240 rfl q2672 :); have q2690 := (fun
     (q2680 : Oom.Holds true q2665) => have q2685 := (Oom.fuse_pos _ _ _ _ _ _ q2684 rfl rfl rfl false _ q2676 q2680 :); have q2689 := (Oom.fuse_pos _ _ _ _ _ _ q2688 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q2686 q2680 :); (q2666 q2685 q2689 :) :); (Oom.pivot _ _ q2679 q2690 :)
   let q2693 := width ((Fin q5 × q3.Site × q3.Site ⊕ Bool × Fin q4 × q3.Site) ⊕ Bool × Fin c.k → Fin q2627)
   let q2694 := Oom.L q2693
   let q2695 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2694 (Oom.dot (Int.ofNat 1) q2664 Oom.dotZ))
   let q2697 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2694 q1240)
   have q2711 := Oom.fuse_right _ _ _ _ _ _ q1501 q2664 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2712 := Oom.fuse_cancel _ _ _ _ _ _ q2711 q2694 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2713 := Oom.fuse_both _ _ _ _ _ _ q2712 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2717 := fun (q2692 : Oom.Miss false q2695 → False)
     (q2696 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true q1241 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true q1245 → False)
     (q2698 : Oom.Miss true q678) (q2699 : Oom.Miss true q1342) (q2700 : Oom.Miss true q1087) (q2701 : Oom.Miss true q1483) (q2702 : Oom.Miss true q2532) (q2703 : Oom.Miss true q2665) (q2704 : Oom.Miss true q1241)
     (q2705 : Oom.Miss true q2336) (q2706 : Oom.Miss true q1244) (q2707 : Oom.Miss true q1245) => have q2709 := (fun (q2708 : Oom.Miss false q2695) => q2692 q2708 :); have q2716 := (fun (q2710 : Oom.Holds false q2695) =>
     have q2714 := (Oom.fuse_pos _ _ _ _ _ _ q2713 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2703 q2710 :); (q2696 q2698 q2699 q2700 q2701 q2702 q2714 q2704 q2705 q2706 q2707 :) :); (Oom.pivot _ _ q2709 q2716 :)
   have q2718 := Oom.Laws.L_leRow _ _ (@Oom.eq_le q2693 _ (@width_fun _ _ _ (@Finite.instSum _ _ q1573 q1574) (@instFinitePinFin q2627)))
   let q2721 := Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 2)) q1240)
   have q2737 := fun (q2719 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 2)) Oom.dotZ)) → False)
     (q2720 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true q2721 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true q1245 → False)
     (q2722 : Oom.Miss true q678) (q2723 : Oom.Miss true q1342) (q2724 : Oom.Miss true q1087) (q2725 : Oom.Miss true q1483) (q2726 : Oom.Miss true q2532) (q2727 : Oom.Miss true q2697) (q2728 : Oom.Miss true q1241)
     (q2729 : Oom.Miss true q2336) (q2730 : Oom.Miss true q1244) (q2731 : Oom.Miss true q1245) => have q2733 := (fun (q2732 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 2)) Oom.dotZ))) =>
     q2719 q2732 :); have q2736 := (fun (q2734 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 2)) Oom.dotZ))) => q2720 q2722 q2723 q2724 q2725 q2726 q2727 (@Oom.fuse_pos _ _ _ q2721 _ q1241
     (@Oom.fuse_both _ _ _ _ _ q1240 (@Oom.fuse_cancel _ _ _ q1240 _ q1240 q1501 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 6))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q2728 q2734) q2729 q2730 q2731 :); (Oom.pivot _ _ q2733 q2736 :)
   have q2738 := Oom.C.num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true) (@Eq.refl Bool true)
   have q2739 := Oom.fuse_left _ _ _ _ _ _ q44 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2740 := Oom.fuse_cancel _ _ _ _ _ _ q2739 (Oom.L (Nat.clog 2 2)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2741 := Oom.fuse_both _ _ _ _ _ _ q2740 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2742 := Oom.fuse_cancel _ _ _ _ _ _ q50 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2743 := Oom.fuse_both _ _ _ _ _ _ q2742 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2744 := Oom.fuse_pos _ _ _ _ _ _ q2743 rfl rfl rfl true _ Oom.miss_zero q1632
   have q2745 := Oom.fuse_neg _ _ _ _ _ _ q2741 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2744
   have q2746 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 2)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q2738)) q2745
   let q2748 := Nat.clog 2 (c.r ^ shield 1000)
   let q2749 := Oom.L q2748
   let q2750 := Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) q2749 (Oom.dot (Int.ofNat 1) q975 Oom.dotZ))
   have q2765 := Oom.fuse_right _ _ _ _ _ _ q1499 q975 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2766 := Oom.fuse_left _ _ _ _ _ _ q2765 q1082 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2767 := Oom.fuse_left _ _ _ _ _ _ q2766 q1237 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2768 := Oom.fuse_cancel _ _ _ _ _ _ q2767 q2749 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2769 := Oom.fuse_both _ _ _ _ _ _ q2768 Oom.dotU (Int.ofNat 7) (Int.ofNat 10) (Int.ofNat 17) rfl
   have q2773 := fun (q2747 : Oom.Miss false q2750 → False)
     (q2751 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true q2721 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true (Oom.dot
     (Int.ofNat 7) Oom.dotU (Oom.dot (Int.ofNat 1) q2749 q1240)) → False) (q2752 : Oom.Miss true q678) (q2753 : Oom.Miss true q1342) (q2754 : Oom.Miss true q1087) (q2755 : Oom.Miss true q1483) (q2756 : Oom.Miss true q2532)
     (q2757 : Oom.Miss true q2697) (q2758 : Oom.Miss true q2721) (q2759 : Oom.Miss true q2336) (q2760 : Oom.Miss true q1244) (q2761 : Oom.Miss true q1245) => have q2763 := (fun (q2762 : Oom.Miss false q2750) => q2747 q2762 :);
     have q2772 := (fun (q2764 : Oom.Holds false q2750) => have q2770 := (Oom.fuse_pos _ _ _ _ _ _ q2769 rfl rfl rfl true _ q2761 q2764 :); (q2751 q2752 q2753 q2754 q2755 q2756 q2757 q2758 q2759 q2760 q2770 :) :);
     (Oom.pivot _ _ q2763 q2772 :)
   have q2774 := Oom.fuse_right _ _ _ _ _ _ q44 q975 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q2775 := Oom.L (Nat.clog 2 c.r * shield 1000)
   have q2776 := Oom.fuse_left _ _ _ _ _ _ q2774 q2775 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2777 := Oom.fuse_cancel _ _ _ _ _ _ q2776 q2749 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2778 := Oom.fuse_both _ _ _ _ _ _ q2777 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
   have q2779 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 c.r * shield 1000))
   have q2780 := Oom.fuse_left _ _ _ _ _ _ q2774 (Oom.L (shield 1000)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2781 := Oom.fuse_left _ _ _ _ _ _ q2780 (Oom.L (Nat.clog 2 c.r)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2782 := Oom.fuse_cancel _ _ _ _ _ _ q2781 q2775 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2783 := Oom.fuse_both _ _ _ _ _ _ q2782 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
   have q2784 := Oom.fuse_cancel _ _ _ _ _ _ q50 q975 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2785 := Oom.fuse_left _ _ _ _ _ _ q2784 (Oom.L (shield 1000)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2786 := Oom.fuse_cancel _ _ _ _ _ _ q2785 (Oom.L (Nat.clog 2 c.r)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2787 := Oom.fuse_both _ _ _ _ _ _ q2786 Oom.dotU (Int.negSucc 9) (Int.ofNat 0) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
   have q2788 := Oom.fuse_cancel _ _ _ _ _ _ q50 (Oom.L (shield 1000)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2789 := Oom.fuse_both _ _ _ _ _ _ q2788 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) rfl
   have q2790 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000)) Oom.dotZ)) (Oom.Laws.L_num_up _ _ (shield_eq 1000) 10 rfl)
   have q2791 := Oom.fuse_pos _ _ _ _ _ _ q2789 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2790
   have q2792 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.r_eq c)))
   have q2793 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.R))
   have q2794 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (2 ^ c.R))) (Oom.dot (Int.ofNat 1) q975 Oom.dotZ))) q2793
   have q2795 := Oom.fuse_cancel _ _ _ _ _ _ q2784 (Oom.L (Nat.clog 2 (2 ^ c.R))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2796 := Oom.fuse_both _ _ _ _ _ _ q2795 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2797 := Oom.fuse_pos _ _ _ _ _ _ q2796 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2794
   have q2798 := Oom.fuse_left _ _ _ _ _ _ q2774 (Oom.L (Nat.clog 2 (2 ^ c.R))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2799 := Oom.fuse_cancel _ _ _ _ _ _ q2798 (Oom.L (Nat.clog 2 c.r)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2800 := Oom.fuse_both _ _ _ _ _ _ q2799 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2801 := Oom.fuse_neg _ _ _ _ _ _ q2800 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2797
   have q2802 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.r)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (2 ^ c.R))) Oom.dotZ)))) _ q2792 q2801
   have q2803 := Oom.fuse_pos _ _ _ _ _ _ q2787 rfl rfl rfl true _ q2791 (Oom.FM.Forward.toHolds _ _ q2802)
   have q2804 := Oom.fuse_neg _ _ _ _ _ _ q2783 rfl rfl rfl false false q2803
   have q2805 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 188)
   have q2806 := Oom.fuse_cancel _ _ _ _ _ _ q2805 q806 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2807 := Oom.fuse_both _ _ _ _ _ _ q2806 Oom.dotU (Int.negSucc 128) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q2808 := Oom.fuse_pos _ _ _ _ _ _ q2807 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1189
   have q2809 := Oom.fuse_both _ _ _ _ _ _ q2017 Oom.dotU (Int.negSucc 69) (Int.negSucc 58) (Int.negSucc 128) rfl
   have q2810 := Oom.fuse_pos _ _ _ _ _ _ q2809 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2808 q1990
   have q2811 := Oom.fuse_both _ _ _ _ _ _ q2056 Oom.dotU (Int.negSucc 10) (Int.negSucc 58) (Int.negSucc 69) rfl
   have q2812 := Oom.fuse_pos _ _ _ _ _ _ q2811 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2810 q2027
   have q2813 := Oom.fuse_cancel _ _ _ _ _ _ q2774 q2775 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2814 := Oom.fuse_both _ _ _ _ _ _ q2813 Oom.dotU (Int.negSucc 0) (Int.ofNat 10) (Int.negSucc 10) rfl
   have q2815 := Oom.fuse_neg _ _ _ _ _ _ q2814 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2812
   have q2816 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2775 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 c.r)) (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000)) Oom.dotZ))))) (Oom.Miss false
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2775 Oom.dotZ))) _ (And.left q2779) q2804 q2815
   have q2817 := Oom.fuse_cancel _ _ _ _ _ _ q2784 q2775 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2818 := Oom.fuse_both _ _ _ _ _ _ q2817 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) rfl
   have q2819 := Oom.fuse_pos _ _ _ _ _ _ q2818 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2816)
   have q2820 := Oom.fuse_neg _ _ _ _ _ _ q2778 rfl rfl rfl false false q2819
   have q2821 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2749 (Oom.dot (Int.ofNat 1) q2775 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q2748 _ (@Oom.C.pow _ _)) q2820
   let q2823 := Oom.L (q2332 + q2748)
   let q2824 := Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q2823 q1240)
   have q2840 := Oom.fuse_left _ _ _ _ _ _ q2481 q2333 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2841 := Oom.fuse_cancel _ _ _ _ _ _ q2840 q2823 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2842 := Oom.fuse_both _ _ _ _ _ _ q2841 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
   have q2844 := Oom.fuse_left _ _ _ _ _ _ q2481 q2749 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2845 := Oom.fuse_cancel _ _ _ _ _ _ q2844 q2823 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2846 := Oom.fuse_both _ _ _ _ _ _ q2845 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
   have q2849 := fun (q2822 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true q2721 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true q2824 → False)
     (q2825 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2823 (Oom.dot (Int.ofNat 1) q2333 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2823 (Oom.dot
     (Int.ofNat 1) q2749 Oom.dotZ))) → False) (q2826 : Oom.Miss true q678) (q2827 : Oom.Miss true q1342) (q2828 : Oom.Miss true q1087) (q2829 : Oom.Miss true q1483) (q2830 : Oom.Miss true q2532) (q2831 : Oom.Miss true q2697)
     (q2832 : Oom.Miss true q2721) (q2833 : Oom.Miss true q2336) (q2834 : Oom.Miss true q1244) (q2835 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.ofNat 1) q2749 q1240))) => have q2838 := (fun
     (q2836 : Oom.Miss true q2824) => q2822 q2826 q2827 q2828 q2829 q2830 q2831 q2832 q2833 q2834 q2836 :); have q2848 := (fun (q2839 : Oom.Holds true q2824) => have q2843 := (Oom.fuse_pos _ _ _ _ _ _ q2842 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2833 q2839 :); have q2847 := (Oom.fuse_pos _ _ _ _ _ _ q2846 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2835 q2839 :); (q2825 q2843 q2847 :) :);
     (Oom.pivot _ _ q2838 q2848 :)
   let q2851 := Oom.L (Nat.clog 2 (book₁ f))
   let q2852 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2851 (Oom.dot (Int.ofNat 1) q2823 Oom.dotZ))
   let q2854 := Oom.dot (Int.ofNat 1) q2851 q1240
   have q2868 := Oom.fuse_right _ _ _ _ _ _ q1501 q2823 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2869 := Oom.fuse_cancel _ _ _ _ _ _ q2868 q2851 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2870 := Oom.fuse_both _ _ _ _ _ _ q2869 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
   have q2874 := fun (q2850 : Oom.Miss false q2852 → False)
     (q2853 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true q2721 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true (Oom.dot
     (Int.ofNat 6) Oom.dotU q2854) → False) (q2855 : Oom.Miss true q678) (q2856 : Oom.Miss true q1342) (q2857 : Oom.Miss true q1087) (q2858 : Oom.Miss true q1483) (q2859 : Oom.Miss true q2532) (q2860 : Oom.Miss true q2697)
     (q2861 : Oom.Miss true q2721) (q2862 : Oom.Miss true q2336) (q2863 : Oom.Miss true q1244) (q2864 : Oom.Miss true q2824) => have q2866 := (fun (q2865 : Oom.Miss false q2852) => q2850 q2865 :); have q2873 := (fun
     (q2867 : Oom.Holds false q2852) => have q2871 := (Oom.fuse_pos _ _ _ _ _ _ q2870 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2864 q2867 :);
     (q2853 q2855 q2856 q2857 q2858 q2859 q2860 q2861 q2862 q2863 q2871 :) :); (Oom.pivot _ _ q2866 q2873 :)
   have q2875 := Oom.fuse_right _ _ _ _ _ _ q44 q2823 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2876 := Oom.fuse_left _ _ _ _ _ _ q2875 (Oom.L (Nat.clog 2 (f.w * c.r ^ shield 1000))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2877 := Oom.fuse_cancel _ _ _ _ _ _ q2876 q2851 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2878 := Oom.fuse_both _ _ _ _ _ _ q2877 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2879 := Oom.fuse_cancel _ _ _ _ _ _ q50 q2823 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2880 := Oom.fuse_cancel _ _ _ _ _ _ q2879 (Oom.L (Nat.clog 2 (f.w * c.r ^ shield 1000))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2881 := Oom.fuse_both _ _ _ _ _ _ q2880 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2882 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (f.w * c.r ^ shield 1000))) (Oom.dot (Int.ofNat 1) q2823 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ _))
   have q2883 := Oom.fuse_pos _ _ _ _ _ _ q2881 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2882
   have q2884 := Oom.fuse_neg _ _ _ _ _ _ q2878 rfl rfl rfl false false q2883
   have q2885 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2851 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (f.w * c.r ^ shield 1000))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
     (@Oom.Push.cLog _ _ (@Oom.eq_le _ _ rfl))) q2884
   let q2887 := Oom.dot (Int.ofNat 5) Oom.dotU q2854
   let q2888 := Oom.L (Nat.clog 2 2 + Nat.clog 2 (book₁ f))
   let q2889 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q2888 q1240)
   have q2906 := Oom.fuse_left _ _ _ _ _ _ q2481 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2907 := Oom.fuse_cancel _ _ _ _ _ _ q2906 q2888 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2908 := Oom.fuse_both _ _ _ _ _ _ q2907 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
   have q2910 := Oom.fuse_left _ _ _ _ _ _ q2481 q2851 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2911 := Oom.fuse_cancel _ _ _ _ _ _ q2910 q2888 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2912 := Oom.fuse_both _ _ _ _ _ _ q2911 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
   have q2915 := fun (q2886 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true q2721 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true q2887 → Oom.Miss true q2889 → False)
     (q2890 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2888 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 2)) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2888 (Oom.dot
     (Int.ofNat 1) q2851 Oom.dotZ))) → False) (q2891 : Oom.Miss true q678) (q2892 : Oom.Miss true q1342) (q2893 : Oom.Miss true q1087) (q2894 : Oom.Miss true q1483) (q2895 : Oom.Miss true q2532) (q2896 : Oom.Miss true q2697)
     (q2897 : Oom.Miss true q2721) (q2898 : Oom.Miss true q2336) (q2899 : Oom.Miss true q1244) (q2900 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU q2854)) => have q2902 := (Oom.weaken true true (Int.ofNat 5)
     (Int.ofNat 6) q2854 rfl q2900 :); have q2904 := (fun (q2901 : Oom.Miss true q2889) => q2886 q2891 q2892 q2893 q2894 q2895 q2896 q2897 q2898 q2899 q2902 q2901 :); have q2914 := (fun (q2905 : Oom.Holds true q2889) =>
     have q2909 := (Oom.fuse_pos _ _ _ _ _ _ q2908 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2897 q2905 :); have q2913 := (Oom.fuse_pos _ _ _ _ _ _ q2912 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q2900 q2905 :); (q2890 q2909 q2913 :) :); (Oom.pivot _ _ q2904 q2914 :)
   let q2917 := Nat.clog 2 (2 * book₁ f)
   let q2918 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2917) (Oom.dot (Int.ofNat 1) q2888 Oom.dotZ))
   have q2934 := Oom.fuse_right _ _ _ _ _ _ q1501 q2888 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2935 := Oom.fuse_cancel _ _ _ _ _ _ q2934 (Oom.L q2917) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2936 := Oom.fuse_both _ _ _ _ _ _ q2935 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q2940 := fun (q2916 : Oom.Miss false q2918 → False)
     (q2919 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true q2721 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true q2887 → Oom.Miss true
     (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2917) q1240)) → False) (q2920 : Oom.Miss true q678) (q2921 : Oom.Miss true q1342) (q2922 : Oom.Miss true q1087) (q2923 : Oom.Miss true q1483) (q2924 : Oom.Miss true q2532)
     (q2925 : Oom.Miss true q2697) (q2926 : Oom.Miss true q2721) (q2927 : Oom.Miss true q2336) (q2928 : Oom.Miss true q1244) (q2929 : Oom.Miss true q2887) (q2930 : Oom.Miss true q2889) => have q2932 := (fun (q2931 : Oom.Miss false q2918) =>
     q2916 q2931 :); have q2939 := (fun (q2933 : Oom.Holds false q2918) => have q2937 := (Oom.fuse_pos _ _ _ _ _ _ q2936 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2930 q2933 :);
     (q2919 q2920 q2921 q2922 q2923 q2924 q2925 q2926 q2927 q2928 q2929 q2937 :) :); (Oom.pivot _ _ q2932 q2939 :)
   let q2942 := max q2917 (Nat.clog 2 1)
   let q2943 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2942) q1240)
   have q2960 := Oom.fuse_left _ _ _ _ _ _ q2481 (Oom.L q2917) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2961 := Oom.fuse_cancel _ _ _ _ _ _ q2960 (Oom.L q2942) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2962 := Oom.fuse_both _ _ _ _ _ _ q2961 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q2964 := Oom.fuse_left _ _ _ _ _ _ q2481 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2965 := Oom.fuse_cancel _ _ _ _ _ _ q2964 (Oom.L q2942) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2966 := Oom.fuse_both _ _ _ _ _ _ q2965 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q2969 := fun (q2941 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true q2721 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true q2887 → Oom.Miss true q2943 → False)
     (q2944 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2942) (Oom.dot (Int.ofNat 1) (Oom.L q2917) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2942)
     (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) → False) (q2945 : Oom.Miss true q678) (q2946 : Oom.Miss true q1342) (q2947 : Oom.Miss true q1087) (q2948 : Oom.Miss true q1483) (q2949 : Oom.Miss true q2532)
     (q2950 : Oom.Miss true q2697) (q2951 : Oom.Miss true q2721) (q2952 : Oom.Miss true q2336) (q2953 : Oom.Miss true q1244) (q2954 : Oom.Miss true q2887) (q2955 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1)
     (Oom.L q2917) q1240))) => have q2958 := (fun (q2956 : Oom.Miss true q2943) => q2941 q2945 q2946 q2947 q2948 q2949 q2950 q2951 q2952 q2953 q2954 q2956 :); have q2968 := (fun (q2959 : Oom.Holds true q2943) =>
     have q2963 := (Oom.fuse_pos _ _ _ _ _ _ q2962 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2955 q2959 :); have q2967 := (Oom.fuse_pos _ _ _ _ _ _ q2966 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q2949 q2959 :); (q2944 q2963 q2967 :) :); (Oom.pivot _ _ q2958 q2968 :)
   let q2971 := Oom.L (q2942 + 1)
   let q2972 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2971 q1240)
   have q2989 := Oom.fuse_left _ _ _ _ _ _ q2481 (Oom.L q2942) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2990 := Oom.fuse_cancel _ _ _ _ _ _ q2989 q2971 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2991 := Oom.fuse_both _ _ _ _ _ _ q2990 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q2995 := fun (q2970 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true q2721 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true q2887 → Oom.Miss true q2972 → False)
     (q2973 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2971 (Oom.dot (Int.ofNat 1) (Oom.L q2942) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2971 (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q2974 : Oom.Miss true q678) (q2975 : Oom.Miss true q1342) (q2976 : Oom.Miss true q1087) (q2977 : Oom.Miss true q1483) (q2978 : Oom.Miss true q2532) (q2979 : Oom.Miss true q2697)
     (q2980 : Oom.Miss true q2721) (q2981 : Oom.Miss true q2336) (q2982 : Oom.Miss true q1244) (q2983 : Oom.Miss true q2887) (q2984 : Oom.Miss true q2943) => have q2987 := (fun (q2985 : Oom.Miss true q2972) =>
     q2970 q2974 q2975 q2976 q2977 q2978 q2979 q2980 q2981 q2982 q2983 q2985 :); have q2994 := (fun (q2988 : Oom.Holds true q2972) => have q2992 := (Oom.fuse_pos _ _ _ _ _ _ q2991 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q2984 q2988 :); (q2973 q2992 (@Oom.fuse_pos _ _ _ _ q2972 q1483 (@Oom.fuse_both _ _ _ _ _ q1482 (@Oom.fuse_cancel _ _ _ _ q1240 q1482 q2619 q2971 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
     (Int.ofNat 5))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2977 q2988) :) :); (Oom.pivot _ _ q2987 q2994 :)
   let q2997 := Oom.L (width (Signed (book₁ f)))
   let q2998 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2997 (Oom.dot (Int.ofNat 1) q2971 Oom.dotZ))
   have q3014 := Oom.fuse_right _ _ _ _ _ _ q1501 q2971 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3015 := Oom.fuse_cancel _ _ _ _ _ _ q3014 q2997 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3016 := Oom.fuse_both _ _ _ _ _ _ q3015 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q3020 := fun (q2996 : Oom.Miss false q2998 → False)
     (q2999 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true q2721 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true q2887 → Oom.Miss true
     (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2997 q1240)) → False) (q3000 : Oom.Miss true q678) (q3001 : Oom.Miss true q1342) (q3002 : Oom.Miss true q1087) (q3003 : Oom.Miss true q1483) (q3004 : Oom.Miss true q2532)
     (q3005 : Oom.Miss true q2697) (q3006 : Oom.Miss true q2721) (q3007 : Oom.Miss true q2336) (q3008 : Oom.Miss true q1244) (q3009 : Oom.Miss true q2887) (q3010 : Oom.Miss true q2972) => have q3012 := (fun (q3011 : Oom.Miss false q2998) =>
     q2996 q3011 :); have q3019 := (fun (q3013 : Oom.Holds false q2998) => have q3017 := (Oom.fuse_pos _ _ _ _ _ _ q3016 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3010 q3013 :);
     (q2999 q3000 q3001 q3002 q3003 q3004 q3005 q3006 q3007 q3008 q3009 q3017 :) :); (Oom.pivot _ _ q3012 q3019 :)
   have q3021 := Oom.fuse_right _ _ _ _ _ _ q44 q2971 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3022 := Oom.fuse_left _ _ _ _ _ _ q3021 (Oom.L (Nat.clog 2 (2 * book₁ f + 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3023 := Oom.fuse_cancel _ _ _ _ _ _ q3022 q2997 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3024 := Oom.fuse_both _ _ _ _ _ _ q3023 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3025 := Oom.fuse_cancel _ _ _ _ _ _ q50 q2971 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3026 := Oom.fuse_cancel _ _ _ _ _ _ q3025 (Oom.L (Nat.clog 2 (2 * book₁ f + 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3027 := Oom.fuse_both _ _ _ _ _ _ q3026 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3028 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (2 * book₁ f + 1))) (Oom.dot (Int.ofNat 1) q2971 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _))
   have q3029 := Oom.fuse_pos _ _ _ _ _ _ q3027 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3028
   have q3030 := Oom.fuse_neg _ _ _ _ _ _ q3024 rfl rfl rfl false false q3029
   have q3031 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2997 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (2 * book₁ f + 1))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
     (@Signed.width_eq _))) q3030
   let q3033 := Oom.L (q2693 + width (Signed (book₁ f)))
   let q3034 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q3033 q1240)
   have q3051 := Oom.fuse_left _ _ _ _ _ _ q2481 q2694 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3052 := Oom.fuse_cancel _ _ _ _ _ _ q3051 q3033 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3053 := Oom.fuse_both _ _ _ _ _ _ q3052 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q3055 := Oom.fuse_left _ _ _ _ _ _ q2481 q2997 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3056 := Oom.fuse_cancel _ _ _ _ _ _ q3055 q3033 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3057 := Oom.fuse_both _ _ _ _ _ _ q3056 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q3060 := fun (q3032 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true q2721 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true q3034 → Oom.Miss true q2887 → False)
     (q3035 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3033 (Oom.dot (Int.ofNat 1) q2694 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3033 (Oom.dot
     (Int.ofNat 1) q2997 Oom.dotZ))) → False) (q3036 : Oom.Miss true q678) (q3037 : Oom.Miss true q1342) (q3038 : Oom.Miss true q1087) (q3039 : Oom.Miss true q1483) (q3040 : Oom.Miss true q2532) (q3041 : Oom.Miss true q2697)
     (q3042 : Oom.Miss true q2721) (q3043 : Oom.Miss true q2336) (q3044 : Oom.Miss true q1244) (q3045 : Oom.Miss true q2887) (q3046 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2997 q1240))) => have q3049 := (fun
     (q3047 : Oom.Miss true q3034) => q3032 q3036 q3037 q3038 q3039 q3040 q3041 q3042 q3043 q3044 q3047 q3045 :); have q3059 := (fun (q3050 : Oom.Holds true q3034) => have q3054 := (Oom.fuse_pos _ _ _ _ _ _ q3053 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3041 q3050 :); have q3058 := (Oom.fuse_pos _ _ _ _ _ _ q3057 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3046 q3050 :); (q3035 q3054 q3058 :) :);
     (Oom.pivot _ _ q3049 q3059 :)
   let q3062 := width (((Fin q5 × q3.Site × q3.Site ⊕ Bool × Fin q4 × q3.Site) ⊕ Bool × Fin c.k → Fin q2627) × Signed (book₁ f))
   let q3063 := Oom.L q3062
   let q3064 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3063 (Oom.dot (Int.ofNat 1) q3033 Oom.dotZ))
   let q3066 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q3063 q1240)
   have q3081 := Oom.fuse_right _ _ _ _ _ _ q1501 q3033 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3082 := Oom.fuse_cancel _ _ _ _ _ _ q3081 q3063 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3083 := Oom.fuse_both _ _ _ _ _ _ q3082 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q3087 := fun (q3061 : Oom.Miss false q3064 → False)
     (q3065 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true q2721 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true q3066 → Oom.Miss true q2887 → False)
     (q3067 : Oom.Miss true q678) (q3068 : Oom.Miss true q1342) (q3069 : Oom.Miss true q1087) (q3070 : Oom.Miss true q1483) (q3071 : Oom.Miss true q2532) (q3072 : Oom.Miss true q2697) (q3073 : Oom.Miss true q2721)
     (q3074 : Oom.Miss true q2336) (q3075 : Oom.Miss true q1244) (q3076 : Oom.Miss true q3034) (q3077 : Oom.Miss true q2887) => have q3079 := (fun (q3078 : Oom.Miss false q3064) => q3061 q3078 :); have q3086 := (fun
     (q3080 : Oom.Holds false q3064) => have q3084 := (Oom.fuse_pos _ _ _ _ _ _ q3083 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3076 q3080 :);
     (q3065 q3067 q3068 q3069 q3070 q3071 q3072 q3073 q3074 q3075 q3084 q3077 :) :); (Oom.pivot _ _ q3079 q3086 :)
   have q3089 := fun (q3088 : (Fin q5 × q3.Site × q3.Site ⊕ Bool × Fin q4 × q3.Site) ⊕ Bool × Fin c.k) => @instFinitePinFin q2627
   have q3090 := @instFinitePinForall _ _ _ (@Finite.instSum _ _ q1573 q1574) q3089
   have q3091 := @width_prod _ _ _ _ q3090 (@Signed.instFinitePin (book₁ f))
   let q3093 := max (Nat.clog 2 (book₁ f)) (Nat.clog 2 1)
   let q3094 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q3093) q1240)
   have q3113 := fun (q3092 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true q2721 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true q3066 → Oom.Miss true q3094 → False)
     (q3095 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3093) (Oom.dot (Int.ofNat 1) q2851 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3093) (Oom.dot
     (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) → False) (q3096 : Oom.Miss true q678) (q3097 : Oom.Miss true q1342) (q3098 : Oom.Miss true q1087) (q3099 : Oom.Miss true q1483) (q3100 : Oom.Miss true q2532)
     (q3101 : Oom.Miss true q2697) (q3102 : Oom.Miss true q2721) (q3103 : Oom.Miss true q2336) (q3104 : Oom.Miss true q1244) (q3105 : Oom.Miss true q3066) (q3106 : Oom.Miss true q2887) => have q3109 := (fun (q3107 : Oom.Miss true q3094) =>
     q3092 q3096 q3097 q3098 q3099 q3100 q3101 q3102 q3103 q3104 q3105 q3107 :); have q3112 := (fun (q3110 : Oom.Holds true q3094) => q3095 (@Oom.fuse_pos _ _ _ _ q3094 q2887 (@Oom.fuse_both _ _ _ _ _ q2854
     (@Oom.fuse_cancel _ _ _ _ q1240 q2854 q2910 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 5))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3106 q3110) (@Oom.fuse_pos _ _ _ _ q3094 q2532
     (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q1240 _ q2964 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 5))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3100 q3110) :);
     (Oom.pivot _ _ q3109 q3112 :)
   let q3115 := Oom.L (q3093 + 1)
   let q3116 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q3115 q1240)
   have q3133 := Oom.fuse_left _ _ _ _ _ _ q2481 (Oom.L q3093) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3134 := Oom.fuse_cancel _ _ _ _ _ _ q3133 q3115 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3135 := Oom.fuse_both _ _ _ _ _ _ q3134 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q3139 := fun (q3114 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true q2721 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true q3066 → Oom.Miss true q3116 → False)
     (q3117 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3115 (Oom.dot (Int.ofNat 1) (Oom.L q3093) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3115 (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q3118 : Oom.Miss true q678) (q3119 : Oom.Miss true q1342) (q3120 : Oom.Miss true q1087) (q3121 : Oom.Miss true q1483) (q3122 : Oom.Miss true q2532) (q3123 : Oom.Miss true q2697)
     (q3124 : Oom.Miss true q2721) (q3125 : Oom.Miss true q2336) (q3126 : Oom.Miss true q1244) (q3127 : Oom.Miss true q3066) (q3128 : Oom.Miss true q3094) => have q3131 := (fun (q3129 : Oom.Miss true q3116) =>
     q3114 q3118 q3119 q3120 q3121 q3122 q3123 q3124 q3125 q3126 q3127 q3129 :); have q3138 := (fun (q3132 : Oom.Holds true q3116) => have q3136 := (Oom.fuse_pos _ _ _ _ _ _ q3135 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q3128 q3132 :); (q3117 q3136 (@Oom.fuse_pos _ _ _ _ q3116 q1483 (@Oom.fuse_both _ _ _ _ _ q1482 (@Oom.fuse_cancel _ _ _ _ q1240 q1482 q2619 q3115 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
     (Int.ofNat 5))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3121 q3132) :) :); (Oom.pivot _ _ q3131 q3138 :)
   let q3141 := book₁ f + 1
   let q3142 := width (Fin q3141 × Fin q3141)
   let q3143 := Oom.L q3142
   let q3144 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3143 (Oom.dot (Int.ofNat 1) q3115 Oom.dotZ))
   have q3160 := Oom.fuse_right _ _ _ _ _ _ q1501 q3115 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3161 := Oom.fuse_cancel _ _ _ _ _ _ q3160 q3143 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3162 := Oom.fuse_both _ _ _ _ _ _ q3161 Oom.dotU (Int.ofNat 3) (Int.ofNat 1) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q3166 := fun (q3140 : Oom.Miss false q3144 → False)
     (q3145 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true q2721 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true q3066 → Oom.Miss true
     (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q3143 q1240)) → False) (q3146 : Oom.Miss true q678) (q3147 : Oom.Miss true q1342) (q3148 : Oom.Miss true q1087) (q3149 : Oom.Miss true q1483) (q3150 : Oom.Miss true q2532)
     (q3151 : Oom.Miss true q2697) (q3152 : Oom.Miss true q2721) (q3153 : Oom.Miss true q2336) (q3154 : Oom.Miss true q1244) (q3155 : Oom.Miss true q3066) (q3156 : Oom.Miss true q3116) => have q3158 := (fun (q3157 : Oom.Miss false q3144) =>
     q3140 q3157 :); have q3165 := (fun (q3159 : Oom.Holds false q3144) => have q3163 := (Oom.fuse_pos _ _ _ _ _ _ q3162 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3156 q3159 :);
     (q3145 q3146 q3147 q3148 q3149 q3150 q3151 q3152 q3153 q3154 q3155 q3163 :) :); (Oom.pivot _ _ q3158 q3165 :)
   have q3167 := Oom.Laws.L_leRow _ _ (@Oom.eq_le q3142 _ (@width_prod _ _ _ _ (@instFinitePinFin q3141) (@instFinitePinFin q3141)))
   have q3168 := Oom.fuse_right _ _ _ _ _ _ q44 q3115 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q3169 := width (Fin q3141)
   let q3170 := Oom.L (q3169 + q3169)
   have q3171 := Oom.fuse_left _ _ _ _ _ _ q3168 q3170 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3172 := Oom.fuse_cancel _ _ _ _ _ _ q3171 q3143 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3173 := Oom.fuse_both _ _ _ _ _ _ q3172 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3174 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin q3141))
   have q3175 := Oom.fuse_cancel _ _ _ _ _ _ q50 q3115 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3176 := Oom.fuse_cancel _ _ _ _ _ _ q3175 (Oom.L (Nat.clog 2 q3141)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3177 := Oom.fuse_both _ _ _ _ _ _ q3176 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3178 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q3141)) (Oom.dot (Int.ofNat 1) q3115 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _))
   have q3179 := Oom.fuse_pos _ _ _ _ _ _ q3177 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3178
   have q3180 := Oom.fuse_left _ _ _ _ _ _ q3168 (Oom.L (Nat.clog 2 q3141)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3181 := Oom.fuse_cancel _ _ _ _ _ _ q3180 (Oom.L q3169) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3182 := Oom.fuse_both _ _ _ _ _ _ q3181 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3183 := Oom.fuse_neg _ _ _ _ _ _ q3182 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3179
   have q3184 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3169) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q3141)) Oom.dotZ)))) _ q3174 q3183
   have q3185 := Oom.fuse_cancel _ _ _ _ _ _ q3175 (Oom.L q3169) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3186 := Oom.fuse_both _ _ _ _ _ _ q3185 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3187 := Oom.fuse_pos _ _ _ _ _ _ q3186 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3184)
   have q3188 := Oom.fuse_left _ _ _ _ _ _ q3168 (Oom.L q3169) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3189 := Oom.fuse_cancel _ _ _ _ _ _ q3188 q3170 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3190 := Oom.fuse_both _ _ _ _ _ _ q3189 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3191 := Oom.fuse_neg _ _ _ _ _ _ q3190 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3187
   let q3192 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3170 (Oom.dot (Int.ofNat 1) (Oom.L q3169) Oom.dotZ))
   have q3193 := Oom.FM.Forward.lift2 (Oom.Miss false q3192) (Oom.Miss false q3192) _ (And.left (@Oom.Laws.L_add_up q3169 q3169 _ rfl)) q3191 q3191
   have q3194 := Oom.fuse_cancel _ _ _ _ _ _ q3175 q3170 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3195 := Oom.fuse_both _ _ _ _ _ _ q3194 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3196 := Oom.fuse_pos _ _ _ _ _ _ q3195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3193)
   have q3197 := Oom.fuse_neg _ _ _ _ _ _ q3173 rfl rfl rfl false false q3196
   have q3198 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3143 (Oom.dot (Int.ofNat 1) q3170 Oom.dotZ)))) _ q3167 q3197
   let q3200 := Oom.L (q3062 + q3142)
   let q3201 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q3200 q1240)
   have q3218 := Oom.fuse_left _ _ _ _ _ _ q2481 q3063 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3219 := Oom.fuse_cancel _ _ _ _ _ _ q3218 q3200 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3220 := Oom.fuse_both _ _ _ _ _ _ q3219 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q3222 := Oom.fuse_left _ _ _ _ _ _ q2481 q3143 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3223 := Oom.fuse_cancel _ _ _ _ _ _ q3222 q3200 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3224 := Oom.fuse_both _ _ _ _ _ _ q3223 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q3227 := fun (q3199 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true q2721 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true q3201 → False)
     (q3202 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3200 (Oom.dot (Int.ofNat 1) q3063 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3200 (Oom.dot
     (Int.ofNat 1) q3143 Oom.dotZ))) → False) (q3203 : Oom.Miss true q678) (q3204 : Oom.Miss true q1342) (q3205 : Oom.Miss true q1087) (q3206 : Oom.Miss true q1483) (q3207 : Oom.Miss true q2532) (q3208 : Oom.Miss true q2697)
     (q3209 : Oom.Miss true q2721) (q3210 : Oom.Miss true q2336) (q3211 : Oom.Miss true q1244) (q3212 : Oom.Miss true q3066) (q3213 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q3143 q1240))) => have q3216 := (fun
     (q3214 : Oom.Miss true q3201) => q3199 q3203 q3204 q3205 q3206 q3207 q3208 q3209 q3210 q3211 q3214 :); have q3226 := (fun (q3217 : Oom.Holds true q3201) => have q3221 := (Oom.fuse_pos _ _ _ _ _ _ q3220 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3212 q3217 :); have q3225 := (Oom.fuse_pos _ _ _ _ _ _ q3224 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3213 q3217 :); (q3202 q3221 q3225 :) :);
     (Oom.pivot _ _ q3216 q3226 :)
   let q3229 := width (Key ((Fin q5 × q3.Site × q3.Site ⊕ Bool × Fin q4 × q3.Site) ⊕ Bool × Fin c.k) (spool f) (book₁ f))
   let q3230 := Oom.L q3229
   let q3231 := Oom.dot (Int.ofNat 1) q3200 Oom.dotZ
   let q3232 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3230 q3231)
   have q3247 := Oom.fuse_right _ _ _ _ _ _ q1501 q3200 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3248 := Oom.fuse_cancel _ _ _ _ _ _ q3247 q3230 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3249 := Oom.fuse_both _ _ _ _ _ _ q3248 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q3253 := fun (q3228 : Oom.Miss false q3232 → False)
     (q3233 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true q2721 → Oom.Miss true q2336 → Oom.Miss true q1244 → Oom.Miss true (Oom.dot
     (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q3230 q1240)) → False) (q3234 : Oom.Miss true q678) (q3235 : Oom.Miss true q1342) (q3236 : Oom.Miss true q1087) (q3237 : Oom.Miss true q1483) (q3238 : Oom.Miss true q2532)
     (q3239 : Oom.Miss true q2697) (q3240 : Oom.Miss true q2721) (q3241 : Oom.Miss true q2336) (q3242 : Oom.Miss true q1244) (q3243 : Oom.Miss true q3201) => have q3245 := (fun (q3244 : Oom.Miss false q3232) => q3228 q3244 :);
     have q3252 := (fun (q3246 : Oom.Holds false q3232) => have q3250 := (Oom.fuse_pos _ _ _ _ _ _ q3249 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3243 q3246 :);
     (q3233 q3234 q3235 q3236 q3237 q3238 q3239 q3240 q3241 q3242 q3250 :) :); (Oom.pivot _ _ q3245 q3252 :)
   have q3254 := Oom.fuse_right _ _ _ _ _ _ q44 q3200 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q3255 := Oom.L (width ((((Fin q5 × q3.Site × q3.Site ⊕ Bool × Fin q4 × q3.Site) ⊕ Bool × Fin c.k → Fin q2627) × Signed (book₁ f)) × Fin q3141 × Fin q3141))
   have q3256 := Oom.fuse_left _ _ _ _ _ _ q3254 q3255 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3257 := Oom.fuse_cancel _ _ _ _ _ _ q3256 q3230 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3258 := Oom.fuse_both _ _ _ _ _ _ q3257 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3259 := Oom.eq_le _ _ (@width_prod _ _ _ _ (@instFinitePinProd _ _ _ _ q3090 (@Signed.instFinitePin (book₁ f))) (@instFinitePinProd _ _ _ _ (@instFinitePinFin q3141) (@instFinitePinFin q3141)))
   have q3260 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3255 q3231)) (Oom.Laws.L_leRow _ _ q3259)
   have q3261 := Oom.fuse_cancel _ _ _ _ _ _ q50 q3200 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3262 := Oom.fuse_cancel _ _ _ _ _ _ q3261 q3255 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3263 := Oom.fuse_both _ _ _ _ _ _ q3262 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3264 := Oom.fuse_pos _ _ _ _ _ _ q3263 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3260
   have q3265 := Oom.fuse_neg _ _ _ _ _ _ q3258 rfl rfl rfl false false q3264
   have q3266 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3230 (Oom.dot (Int.ofNat 1) q3255 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q3229 _ (@Oom.eq_le q3229 _ (@Key.bus_width _ _ _))) q3265
   let q3268 := Oom.L (Nat.card (Fin f.b) * q3229)
   let q3269 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q3268 q1086)
   have q3285 := Oom.fuse_left _ _ _ _ _ _ q2480 q1237 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3286 := Oom.fuse_left _ _ _ _ _ _ q3285 q3230 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3287 := Oom.fuse_cancel _ _ _ _ _ _ q3286 q3268 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3288 := Oom.fuse_both _ _ _ _ _ _ q3287 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q3292 := fun (q3267 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q3269 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true q2721 → Oom.Miss true q2336 → Oom.Miss true q1244 → False)
     (q3270 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3268 (Oom.dot (Int.ofNat 1) q3230 q1378))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3268 Oom.dotZ)) → False)
     (q3271 : Oom.Miss true q678) (q3272 : Oom.Miss true q1342) (q3273 : Oom.Miss true q1087) (q3274 : Oom.Miss true q1483) (q3275 : Oom.Miss true q2532) (q3276 : Oom.Miss true q2697) (q3277 : Oom.Miss true q2721)
     (q3278 : Oom.Miss true q2336) (q3279 : Oom.Miss true q1244) (q3280 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q3230 q1240))) => have q3283 := (fun (q3281 : Oom.Miss true q3269) =>
     q3267 q3271 q3272 q3281 q3273 q3274 q3275 q3276 q3277 q3278 q3279 :); have q3291 := (fun (q3284 : Oom.Holds true q3269) => have q3289 := (Oom.fuse_pos _ _ _ _ _ _ q3288 rfl rfl rfl false _ q3280 q3284 :); (q3270 q3289
     (@Oom.fuse_pos _ _ _ _ q3269 q1087 (@Oom.fuse_both _ _ _ _ _ q1086 (@Oom.fuse_cancel _ _ _ _ q1086 q1086 q2480 q3268 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q3273 q3284) :) :); (Oom.pivot _ _ q3283 q3291 :)
   let q3294 := Nat.card (Fin f.b → Key ((Fin q5 × q3.Site × q3.Site ⊕ Bool × Fin q4 × q3.Site) ⊕ Bool × Fin c.k) (spool f) (book₁ f))
   let q3295 := Nat.clog 2 q3294
   let q3296 := Oom.L q3295
   let q3297 := Oom.dot (Int.ofNat 1) q3268 Oom.dotZ
   let q3298 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3296 q3297)
   let q3300 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q3296 q1086)
   have q3314 := Oom.fuse_right _ _ _ _ _ _ q1500 q3268 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3315 := Oom.fuse_cancel _ _ _ _ _ _ q3314 q3296 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3316 := Oom.fuse_both _ _ _ _ _ _ q3315 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q3320 := fun (q3293 : Oom.Miss false q3298 → False)
     (q3299 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q3300 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true q2721 → Oom.Miss true q2336 → Oom.Miss true q1244 → False)
     (q3301 : Oom.Miss true q678) (q3302 : Oom.Miss true q1342) (q3303 : Oom.Miss true q3269) (q3304 : Oom.Miss true q1087) (q3305 : Oom.Miss true q1483) (q3306 : Oom.Miss true q2532) (q3307 : Oom.Miss true q2697)
     (q3308 : Oom.Miss true q2721) (q3309 : Oom.Miss true q2336) (q3310 : Oom.Miss true q1244) => have q3312 := (fun (q3311 : Oom.Miss false q3298) => q3293 q3311 :); have q3319 := (fun (q3313 : Oom.Holds false q3298) =>
     have q3317 := (Oom.fuse_pos _ _ _ _ _ _ q3316 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3303 q3313 :); (q3299 q3301 q3302 q3317 q3304 q3305 q3306 q3307 q3308 q3309 q3310 :) :); (Oom.pivot _ _ q3312 q3319 :)
   have q3322 := @Finite.of_fintype (Base.Rung g.toBase) (Fin.fintype q4)
   have q3323 := @Finite.instProd _ _ q3322 (@Euc.Frame.finite c.k q3)
   have q3324 := @Finite.of_fintype (Base.Row g.toBase) (Fin.fintype q5)
   have q3325 := @Finite.instSum _ _ (@Finite.instProd _ _ q3324 q1570) (@Finite.instProd _ _ Bool.instFinite q3323)
   have q3326 := @Key.bus_pin _ (@Finite.instSum _ _ q3325 q1574) (spool f) (book₁ f)
   have q3327 := @instFinitePinForall _ _ _ (@Finite.of_fintype (Slot f) (Fin.fintype f.b)) (fun (q3321 : Slot f) => q3326)
   have q3328 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (@Bus.card _ _ q3327))
   have q3329 := Oom.fuse_right _ _ _ _ _ _ q44 q3268 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q3330 := width (Fin f.b → Key ((Fin q5 × q3.Site × q3.Site ⊕ Bool × Fin q4 × q3.Site) ⊕ Bool × Fin c.k) (spool f) (book₁ f))
   let q3331 := Oom.L (Nat.clog 2 (2 ^ q3330))
   have q3332 := Oom.fuse_left _ _ _ _ _ _ q3329 q3331 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3333 := Oom.fuse_cancel _ _ _ _ _ _ q3332 q3296 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3334 := Oom.fuse_both _ _ _ _ _ _ q3333 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3335 := @Key.bus_pin _ (@Finite.instSum _ _ q1573 q1574) (spool f) (book₁ f)
   have q3336 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fun _ _ _ q1372 q3335))
   let q3337 := Oom.L q3330
   have q3338 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3337 q3297)) q3336
   have q3339 := Oom.fuse_cancel _ _ _ _ _ _ q50 q3268 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3340 := Oom.fuse_cancel _ _ _ _ _ _ q3339 q3337 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3341 := Oom.fuse_both _ _ _ _ _ _ q3340 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3342 := Oom.fuse_pos _ _ _ _ _ _ q3341 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3338
   have q3343 := Oom.fuse_left _ _ _ _ _ _ q3329 q3337 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3344 := Oom.fuse_cancel _ _ _ _ _ _ q3343 q3331 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3345 := Oom.fuse_both _ _ _ _ _ _ q3344 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3346 := Oom.fuse_neg _ _ _ _ _ _ q3345 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3342
   have q3347 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3331 (Oom.dot (Int.ofNat 1) q3337 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ q3330 (@Oom.eq_le _ q3330 (@Oom.C.two q3330))) q3346
   have q3348 := Oom.fuse_cancel _ _ _ _ _ _ q3339 q3331 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3349 := Oom.fuse_both _ _ _ _ _ _ q3348 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3350 := Oom.fuse_pos _ _ _ _ _ _ q3349 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3347)
   have q3351 := Oom.fuse_neg _ _ _ _ _ _ q3334 rfl rfl rfl false false q3350
   have q3352 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3296 (Oom.dot (Int.ofNat 1) q3331 Oom.dotZ)))) _ q3328 q3351
   let q3354 := Nat.clog 2 (c.S ^ shield 1000)
   let q3355 := Oom.L q3354
   let q3356 := Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) q3355 (Oom.dot (Int.ofNat 1) q1004 Oom.dotZ))
   have q3371 := Oom.fuse_right _ _ _ _ _ _ q1499 q1004 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3372 := Oom.fuse_left _ _ _ _ _ _ q3371 q1082 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3373 := Oom.fuse_left _ _ _ _ _ _ q3372 q1237 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3374 := Oom.fuse_cancel _ _ _ _ _ _ q3373 q3355 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3375 := Oom.fuse_both _ _ _ _ _ _ q3374 Oom.dotU (Int.ofNat 7) (Int.ofNat 10) (Int.ofNat 17) rfl
   have q3379 := fun (q3353 : Oom.Miss false q3356 → False)
     (q3357 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q3300 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true q2721 → Oom.Miss true q2336 → Oom.Miss true (Oom.dot
     (Int.ofNat 7) Oom.dotU (Oom.dot (Int.ofNat 1) q3355 q1240)) → False) (q3358 : Oom.Miss true q678) (q3359 : Oom.Miss true q1342) (q3360 : Oom.Miss true q3300) (q3361 : Oom.Miss true q1087) (q3362 : Oom.Miss true q1483)
     (q3363 : Oom.Miss true q2532) (q3364 : Oom.Miss true q2697) (q3365 : Oom.Miss true q2721) (q3366 : Oom.Miss true q2336) (q3367 : Oom.Miss true q1244) => have q3369 := (fun (q3368 : Oom.Miss false q3356) => q3353 q3368 :);
     have q3378 := (fun (q3370 : Oom.Holds false q3356) => have q3376 := (Oom.fuse_pos _ _ _ _ _ _ q3375 rfl rfl rfl true _ q3367 q3370 :); (q3357 q3358 q3359 q3360 q3361 q3362 q3363 q3364 q3365 q3366 q3376 :) :);
     (Oom.pivot _ _ q3369 q3378 :)
   have q3380 := Oom.fuse_right _ _ _ _ _ _ q44 q1004 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q3381 := Oom.L (Nat.clog 2 c.S * shield 1000)
   have q3382 := Oom.fuse_left _ _ _ _ _ _ q3380 q3381 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3383 := Oom.fuse_cancel _ _ _ _ _ _ q3382 q3355 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3384 := Oom.fuse_both _ _ _ _ _ _ q3383 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
   have q3385 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 c.S * shield 1000))
   have q3386 := Oom.fuse_left _ _ _ _ _ _ q3380 (Oom.L (shield 1000)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3387 := Oom.fuse_left _ _ _ _ _ _ q3386 (Oom.L (Nat.clog 2 c.S)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3388 := Oom.fuse_cancel _ _ _ _ _ _ q3387 q3381 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3389 := Oom.fuse_both _ _ _ _ _ _ q3388 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
   have q3390 := Oom.fuse_cancel _ _ _ _ _ _ q50 q1004 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3391 := Oom.fuse_left _ _ _ _ _ _ q3390 (Oom.L (shield 1000)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3392 := Oom.fuse_cancel _ _ _ _ _ _ q3391 (Oom.L (Nat.clog 2 c.S)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3393 := Oom.fuse_both _ _ _ _ _ _ q3392 Oom.dotU (Int.negSucc 9) (Int.ofNat 0) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
   have q3394 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.S_eq c)))
   have q3395 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dS))
   have q3396 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (2 ^ c.dS))) (Oom.dot (Int.ofNat 1) q1004 Oom.dotZ))) q3395
   have q3397 := Oom.fuse_cancel _ _ _ _ _ _ q3390 (Oom.L (Nat.clog 2 (2 ^ c.dS))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3398 := Oom.fuse_both _ _ _ _ _ _ q3397 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3399 := Oom.fuse_pos _ _ _ _ _ _ q3398 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3396
   have q3400 := Oom.fuse_left _ _ _ _ _ _ q3380 (Oom.L (Nat.clog 2 (2 ^ c.dS))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3401 := Oom.fuse_cancel _ _ _ _ _ _ q3400 (Oom.L (Nat.clog 2 c.S)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3402 := Oom.fuse_both _ _ _ _ _ _ q3401 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3403 := Oom.fuse_neg _ _ _ _ _ _ q3402 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3399
   have q3404 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.S)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (2 ^ c.dS))) Oom.dotZ)))) _ q3394 q3403
   have q3405 := Oom.fuse_pos _ _ _ _ _ _ q3393 rfl rfl rfl true _ q2791 (Oom.FM.Forward.toHolds _ _ q3404)
   have q3406 := Oom.fuse_neg _ _ _ _ _ _ q3389 rfl rfl rfl false false q3405
   have q3407 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 247)
   have q3408 := Oom.fuse_cancel _ _ _ _ _ _ q3407 q806 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3409 := Oom.fuse_both _ _ _ _ _ _ q3408 Oom.dotU (Int.negSucc 187) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q3410 := Oom.fuse_pos _ _ _ _ _ _ q3409 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1189
   have q3411 := Oom.fuse_both _ _ _ _ _ _ q2017 Oom.dotU (Int.negSucc 128) (Int.negSucc 58) (Int.negSucc 187) rfl
   have q3412 := Oom.fuse_pos _ _ _ _ _ _ q3411 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3410 q1990
   have q3413 := Oom.fuse_both _ _ _ _ _ _ q2056 Oom.dotU (Int.negSucc 69) (Int.negSucc 58) (Int.negSucc 128) rfl
   have q3414 := Oom.fuse_pos _ _ _ _ _ _ q3413 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3412 q2027
   have q3415 := Oom.fuse_both _ _ _ _ _ _ q2097 Oom.dotU (Int.negSucc 10) (Int.negSucc 58) (Int.negSucc 69) rfl
   have q3416 := Oom.fuse_pos _ _ _ _ _ _ q3415 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3414 q2066
   have q3417 := Oom.fuse_cancel _ _ _ _ _ _ q3380 q3381 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3418 := Oom.fuse_both _ _ _ _ _ _ q3417 Oom.dotU (Int.negSucc 0) (Int.ofNat 10) (Int.negSucc 10) rfl
   have q3419 := Oom.fuse_neg _ _ _ _ _ _ q3418 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3416
   have q3420 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3381 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 c.S)) (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000)) Oom.dotZ))))) (Oom.Miss false
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3381 Oom.dotZ))) _ (And.left q3385) q3406 q3419
   have q3421 := Oom.fuse_cancel _ _ _ _ _ _ q3390 q3381 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3422 := Oom.fuse_both _ _ _ _ _ _ q3421 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) rfl
   have q3423 := Oom.fuse_pos _ _ _ _ _ _ q3422 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3420)
   have q3424 := Oom.fuse_neg _ _ _ _ _ _ q3384 rfl rfl rfl false false q3423
   have q3425 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3355 (Oom.dot (Int.ofNat 1) q3381 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q3354 _ (@Oom.C.pow _ _)) q3424
   let q3427 := Oom.L (q2332 + q3354)
   let q3428 := Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q3427 q1240)
   have q3444 := Oom.fuse_left _ _ _ _ _ _ q2481 q3355 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3445 := Oom.fuse_cancel _ _ _ _ _ _ q3444 q3427 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3446 := Oom.fuse_both _ _ _ _ _ _ q3445 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
   have q3450 := fun (q3426 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q3300 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q3428 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true q2721 → False)
     (q3429 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3427 (Oom.dot (Int.ofNat 1) q2333 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3427 (Oom.dot
     (Int.ofNat 1) q3355 Oom.dotZ))) → False) (q3430 : Oom.Miss true q678) (q3431 : Oom.Miss true q1342) (q3432 : Oom.Miss true q3300) (q3433 : Oom.Miss true q1087) (q3434 : Oom.Miss true q1483) (q3435 : Oom.Miss true q2532)
     (q3436 : Oom.Miss true q2697) (q3437 : Oom.Miss true q2721) (q3438 : Oom.Miss true q2336) (q3439 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.ofNat 1) q3355 q1240))) => have q3442 := (fun
     (q3440 : Oom.Miss true q3428) => q3426 q3430 q3431 q3432 q3433 q3434 q3440 q3435 q3436 q3437 :); have q3449 := (fun (q3443 : Oom.Holds true q3428) => have q3447 := (Oom.fuse_pos _ _ _ _ _ _ q3446 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3439 q3443 :); (q3429 (@Oom.fuse_pos _ _ _ _ q3428 q2336 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q1240 _ q2840 q3427 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
     (Int.ofNat 7))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3438 q3443) q3447 :) :); (Oom.pivot _ _ q3442 q3449 :)
   let q3452 := Oom.L (Nat.clog 2 (book₂ f))
   let q3453 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3452 (Oom.dot (Int.ofNat 1) q3427 Oom.dotZ))
   let q3455 := Oom.dot (Int.ofNat 1) q3452 q1240
   have q3468 := Oom.fuse_right _ _ _ _ _ _ q1501 q3427 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3469 := Oom.fuse_cancel _ _ _ _ _ _ q3468 q3452 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3470 := Oom.fuse_both _ _ _ _ _ _ q3469 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
   have q3474 := fun (q3451 : Oom.Miss false q3453 → False) (q3454 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q3300 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true (Oom.dot
     (Int.ofNat 6) Oom.dotU q3455) → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true q2721 → False) (q3456 : Oom.Miss true q678) (q3457 : Oom.Miss true q1342) (q3458 : Oom.Miss true q3300) (q3459 : Oom.Miss true q1087)
     (q3460 : Oom.Miss true q1483) (q3461 : Oom.Miss true q3428) (q3462 : Oom.Miss true q2532) (q3463 : Oom.Miss true q2697) (q3464 : Oom.Miss true q2721) => have q3466 := (fun (q3465 : Oom.Miss false q3453) => q3451 q3465 :);
     have q3473 := (fun (q3467 : Oom.Holds false q3453) => have q3471 := (Oom.fuse_pos _ _ _ _ _ _ q3470 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3461 q3467 :);
     (q3454 q3456 q3457 q3458 q3459 q3460 q3471 q3462 q3463 q3464 :) :); (Oom.pivot _ _ q3466 q3473 :)
   have q3475 := Oom.fuse_right _ _ _ _ _ _ q44 q3427 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3476 := Oom.fuse_left _ _ _ _ _ _ q3475 (Oom.L (Nat.clog 2 (f.w * c.S ^ shield 1000))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3477 := Oom.fuse_cancel _ _ _ _ _ _ q3476 q3452 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3478 := Oom.fuse_both _ _ _ _ _ _ q3477 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3479 := Oom.fuse_cancel _ _ _ _ _ _ q50 q3427 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3480 := Oom.fuse_cancel _ _ _ _ _ _ q3479 (Oom.L (Nat.clog 2 (f.w * c.S ^ shield 1000))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3481 := Oom.fuse_both _ _ _ _ _ _ q3480 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3482 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (f.w * c.S ^ shield 1000))) (Oom.dot (Int.ofNat 1) q3427 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ _))
   have q3483 := Oom.fuse_pos _ _ _ _ _ _ q3481 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3482
   have q3484 := Oom.fuse_neg _ _ _ _ _ _ q3478 rfl rfl rfl false false q3483
   have q3485 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3452 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (f.w * c.S ^ shield 1000))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
     (@Oom.Push.cLog _ _ (@Oom.eq_le _ _ rfl))) q3484
   let q3487 := Oom.dot (Int.ofNat 5) Oom.dotU q3455
   let q3488 := Oom.L (Nat.clog 2 2 + Nat.clog 2 (book₂ f))
   let q3489 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q3488 q1240)
   have q3505 := Oom.fuse_left _ _ _ _ _ _ q2481 q3452 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3506 := Oom.fuse_cancel _ _ _ _ _ _ q3505 q3488 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3507 := Oom.fuse_both _ _ _ _ _ _ q3506 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
   have q3511 := fun (q3486 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q3300 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q3487 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true q3489 → False)
     (q3490 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3488 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 2)) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3488 (Oom.dot
     (Int.ofNat 1) q3452 Oom.dotZ))) → False) (q3491 : Oom.Miss true q678) (q3492 : Oom.Miss true q1342) (q3493 : Oom.Miss true q3300) (q3494 : Oom.Miss true q1087) (q3495 : Oom.Miss true q1483) (q3496 : Oom.Miss true (Oom.dot
     (Int.ofNat 6) Oom.dotU q3455)) (q3497 : Oom.Miss true q2532) (q3498 : Oom.Miss true q2697) (q3499 : Oom.Miss true q2721) => have q3501 := (Oom.weaken true true (Int.ofNat 5) (Int.ofNat 6) q3455 rfl q3496 :); have q3503 := (fun
     (q3500 : Oom.Miss true q3489) => q3486 q3491 q3492 q3493 q3494 q3495 q3501 q3497 q3498 q3500 :); have q3510 := (fun (q3504 : Oom.Holds true q3489) => have q3508 := (Oom.fuse_pos _ _ _ _ _ _ q3507 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3496 q3504 :); (q3490 (@Oom.fuse_pos _ _ _ _ q3489 q2721 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q1240 _ q2906 q3488 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
     (Int.ofNat 6))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3499 q3504) q3508 :) :); (Oom.pivot _ _ q3503 q3510 :)
   let q3513 := Nat.clog 2 (2 * book₂ f)
   let q3514 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3513) (Oom.dot (Int.ofNat 1) q3488 Oom.dotZ))
   have q3528 := Oom.fuse_right _ _ _ _ _ _ q1501 q3488 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3529 := Oom.fuse_cancel _ _ _ _ _ _ q3528 (Oom.L q3513) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3530 := Oom.fuse_both _ _ _ _ _ _ q3529 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q3534 := fun (q3512 : Oom.Miss false q3514 → False)
     (q3515 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q3300 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q3487 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU
     (Oom.dot (Int.ofNat 1) (Oom.L q3513) q1240)) → False) (q3516 : Oom.Miss true q678) (q3517 : Oom.Miss true q1342) (q3518 : Oom.Miss true q3300) (q3519 : Oom.Miss true q1087) (q3520 : Oom.Miss true q1483) (q3521 : Oom.Miss true q3487)
     (q3522 : Oom.Miss true q2532) (q3523 : Oom.Miss true q2697) (q3524 : Oom.Miss true q3489) => have q3526 := (fun (q3525 : Oom.Miss false q3514) => q3512 q3525 :); have q3533 := (fun (q3527 : Oom.Holds false q3514) =>
     have q3531 := (Oom.fuse_pos _ _ _ _ _ _ q3530 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3524 q3527 :); (q3515 q3516 q3517 q3518 q3519 q3520 q3521 q3522 q3523 q3531 :) :); (Oom.pivot _ _ q3526 q3533 :)
   let q3536 := max q3513 (Nat.clog 2 1)
   let q3537 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q3536) q1240)
   have q3552 := Oom.fuse_left _ _ _ _ _ _ q2481 (Oom.L q3513) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3553 := Oom.fuse_cancel _ _ _ _ _ _ q3552 (Oom.L q3536) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3554 := Oom.fuse_both _ _ _ _ _ _ q3553 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q3558 := fun (q3535 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q3300 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q3487 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true q3537 → False)
     (q3538 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3536) (Oom.dot (Int.ofNat 1) (Oom.L q3513) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3536)
     (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) → False) (q3539 : Oom.Miss true q678) (q3540 : Oom.Miss true q1342) (q3541 : Oom.Miss true q3300) (q3542 : Oom.Miss true q1087) (q3543 : Oom.Miss true q1483)
     (q3544 : Oom.Miss true q3487) (q3545 : Oom.Miss true q2532) (q3546 : Oom.Miss true q2697) (q3547 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q3513) q1240))) => have q3550 := (fun
     (q3548 : Oom.Miss true q3537) => q3535 q3539 q3540 q3541 q3542 q3543 q3544 q3545 q3546 q3548 :); have q3557 := (fun (q3551 : Oom.Holds true q3537) => have q3555 := (Oom.fuse_pos _ _ _ _ _ _ q3554 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3547 q3551 :); (q3538 q3555 (@Oom.fuse_pos _ _ _ _ q3537 q2532 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q1240 _ q2964 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
     (Int.ofNat 5))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3545 q3551) :) :); (Oom.pivot _ _ q3550 q3557 :)
   let q3560 := Oom.L (q3536 + 1)
   let q3561 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q3560 q1240)
   have q3576 := Oom.fuse_left _ _ _ _ _ _ q2481 (Oom.L q3536) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3577 := Oom.fuse_cancel _ _ _ _ _ _ q3576 q3560 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3578 := Oom.fuse_both _ _ _ _ _ _ q3577 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q3582 := fun (q3559 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q3300 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q3487 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true q3561 → False)
     (q3562 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3560 (Oom.dot (Int.ofNat 1) (Oom.L q3536) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3560 (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q3563 : Oom.Miss true q678) (q3564 : Oom.Miss true q1342) (q3565 : Oom.Miss true q3300) (q3566 : Oom.Miss true q1087) (q3567 : Oom.Miss true q1483) (q3568 : Oom.Miss true q3487)
     (q3569 : Oom.Miss true q2532) (q3570 : Oom.Miss true q2697) (q3571 : Oom.Miss true q3537) => have q3574 := (fun (q3572 : Oom.Miss true q3561) => q3559 q3563 q3564 q3565 q3566 q3567 q3568 q3569 q3570 q3572 :); have q3581 := (fun
     (q3575 : Oom.Holds true q3561) => have q3579 := (Oom.fuse_pos _ _ _ _ _ _ q3578 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3571 q3575 :); (q3562 q3579 (@Oom.fuse_pos _ _ _ _ q3561 q1483
     (@Oom.fuse_both _ _ _ _ _ q1482 (@Oom.fuse_cancel _ _ _ _ q1240 q1482 q2619 q3560 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 5))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q3567 q3575) :) :); (Oom.pivot _ _ q3574 q3581 :)
   let q3584 := Oom.L (width (Signed (book₂ f)))
   let q3585 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3584 (Oom.dot (Int.ofNat 1) q3560 Oom.dotZ))
   have q3599 := Oom.fuse_right _ _ _ _ _ _ q1501 q3560 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3600 := Oom.fuse_cancel _ _ _ _ _ _ q3599 q3584 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3601 := Oom.fuse_both _ _ _ _ _ _ q3600 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q3605 := fun (q3583 : Oom.Miss false q3585 → False)
     (q3586 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q3300 → Oom.Miss true q1087 → Oom.Miss true q1483 → Oom.Miss true q3487 → Oom.Miss true q2532 → Oom.Miss true q2697 → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU
     (Oom.dot (Int.ofNat 1) q3584 q1240)) → False) (q3587 : Oom.Miss true q678) (q3588 : Oom.Miss true q1342) (q3589 : Oom.Miss true q3300) (q3590 : Oom.Miss true q1087) (q3591 : Oom.Miss true q1483) (q3592 : Oom.Miss true q3487)
     (q3593 : Oom.Miss true q2532) (q3594 : Oom.Miss true q2697) (q3595 : Oom.Miss true q3561) => have q3597 := (fun (q3596 : Oom.Miss false q3585) => q3583 q3596 :); have q3604 := (fun (q3598 : Oom.Holds false q3585) =>
     have q3602 := (Oom.fuse_pos _ _ _ _ _ _ q3601 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3595 q3598 :); (q3586 q3587 q3588 q3589 q3590 q3591 q3592 q3593 q3594 q3602 :) :); (Oom.pivot _ _ q3597 q3604 :)
   have q3606 := Oom.fuse_right _ _ _ _ _ _ q44 q3560 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3607 := Oom.fuse_left _ _ _ _ _ _ q3606 (Oom.L (Nat.clog 2 (2 * book₂ f + 1))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3608 := Oom.fuse_cancel _ _ _ _ _ _ q3607 q3584 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3609 := Oom.fuse_both _ _ _ _ _ _ q3608 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3610 := Oom.fuse_cancel _ _ _ _ _ _ q50 q3560 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3611 := Oom.fuse_cancel _ _ _ _ _ _ q3610 (Oom.L (Nat.clog 2 (2 * book₂ f + 1))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3612 := Oom.fuse_both _ _ _ _ _ _ q3611 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3613 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (2 * book₂ f + 1))) (Oom.dot (Int.ofNat 1) q3560 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _))
   have q3614 := Oom.fuse_pos _ _ _ _ _ _ q3612 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3613
   have q3615 := Oom.fuse_neg _ _ _ _ _ _ q3609 rfl rfl rfl false false q3614
   have q3616 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3584 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (2 * book₂ f + 1))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
     (@Signed.width_eq _))) q3615
   let q3618 := Oom.L (q2693 + width (Signed (book₂ f)))
   let q3619 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q3618 q1240)
   have q3634 := Oom.fuse_left _ _ _ _ _ _ q2481 q3584 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3635 := Oom.fuse_cancel _ _ _ _ _ _ q3634 q3618 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3636 := Oom.fuse_both _ _ _ _ _ _ q3635 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q3640 := fun (q3617 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q3300 → Oom.Miss true q1087 → Oom.Miss true q3619 → Oom.Miss true q1483 → Oom.Miss true q3487 → Oom.Miss true q2532 → False) (q3620 : Oom.Miss false
     (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3618 (Oom.dot (Int.ofNat 1) q2694 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3618 (Oom.dot (Int.ofNat 1) q3584 Oom.dotZ))) → False)
     (q3621 : Oom.Miss true q678) (q3622 : Oom.Miss true q1342) (q3623 : Oom.Miss true q3300) (q3624 : Oom.Miss true q1087) (q3625 : Oom.Miss true q1483) (q3626 : Oom.Miss true q3487) (q3627 : Oom.Miss true q2532)
     (q3628 : Oom.Miss true q2697) (q3629 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q3584 q1240))) => have q3632 := (fun (q3630 : Oom.Miss true q3619) => q3617 q3621 q3622 q3623 q3624 q3630 q3625 q3626 q3627 :);
     have q3639 := (fun (q3633 : Oom.Holds true q3619) => have q3637 := (Oom.fuse_pos _ _ _ _ _ _ q3636 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3629 q3633 :); (q3620 (@Oom.fuse_pos _ _ _ _ q3619 q2697
     (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q1240 _ q3051 q3618 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3628 q3633) q3637 :) :);
     (Oom.pivot _ _ q3632 q3639 :)
   let q3642 := width (((Fin q5 × q3.Site × q3.Site ⊕ Bool × Fin q4 × q3.Site) ⊕ Bool × Fin c.k → Fin q2627) × Signed (book₂ f))
   let q3643 := Oom.L q3642
   let q3644 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3643 (Oom.dot (Int.ofNat 1) q3618 Oom.dotZ))
   let q3646 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q3643 q1240)
   have q3658 := Oom.fuse_right _ _ _ _ _ _ q1501 q3618 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3659 := Oom.fuse_cancel _ _ _ _ _ _ q3658 q3643 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3660 := Oom.fuse_both _ _ _ _ _ _ q3659 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q3664 := fun (q3641 : Oom.Miss false q3644 → False)
     (q3645 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q3300 → Oom.Miss true q1087 → Oom.Miss true q3646 → Oom.Miss true q1483 → Oom.Miss true q3487 → Oom.Miss true q2532 → False) (q3647 : Oom.Miss true q678)
     (q3648 : Oom.Miss true q1342) (q3649 : Oom.Miss true q3300) (q3650 : Oom.Miss true q1087) (q3651 : Oom.Miss true q3619) (q3652 : Oom.Miss true q1483) (q3653 : Oom.Miss true q3487) (q3654 : Oom.Miss true q2532) => have q3656 := (fun
     (q3655 : Oom.Miss false q3644) => q3641 q3655 :); have q3663 := (fun (q3657 : Oom.Holds false q3644) => have q3661 := (Oom.fuse_pos _ _ _ _ _ _ q3660 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3651 q3657 :);
     (q3645 q3647 q3648 q3649 q3650 q3661 q3652 q3653 q3654 :) :); (Oom.pivot _ _ q3656 q3663 :)
   have q3665 := Oom.Laws.L_leRow _ _ (@Oom.eq_le q3642 _ (@width_prod _ _ _ _ q3090 (@Signed.instFinitePin _)))
   let q3667 := max (Nat.clog 2 (book₂ f)) (Nat.clog 2 1)
   let q3668 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q3667) q1240)
   have q3683 := fun (q3666 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q3300 → Oom.Miss true q1087 → Oom.Miss true q3646 → Oom.Miss true q3668 → Oom.Miss true q1483 → False) (q3669 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3667) (Oom.dot (Int.ofNat 1) q3452 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3667) (Oom.dot (Int.ofNat 1) (Oom.L
     (Nat.clog 2 1)) Oom.dotZ))) → False) (q3670 : Oom.Miss true q678) (q3671 : Oom.Miss true q1342) (q3672 : Oom.Miss true q3300) (q3673 : Oom.Miss true q1087) (q3674 : Oom.Miss true q3646) (q3675 : Oom.Miss true q1483)
     (q3676 : Oom.Miss true q3487) (q3677 : Oom.Miss true q2532) => have q3679 := (fun (q3678 : Oom.Miss true q3668) => q3666 q3670 q3671 q3672 q3673 q3674 q3678 q3675 :); have q3682 := (fun (q3680 : Oom.Holds true q3668) => q3669
     (@Oom.fuse_pos _ _ _ _ q3668 q3487 (@Oom.fuse_both _ _ _ _ _ q3455 (@Oom.fuse_cancel _ _ _ _ q1240 q3455 q3505 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 5))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q3676 q3680) (@Oom.fuse_pos _ _ _ _ q3668 q2532 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q1240 _ q2964 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 5))) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3677 q3680) :); (Oom.pivot _ _ q3679 q3682 :)
   let q3685 := Oom.L (q3667 + 1)
   let q3686 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q3685 q1240)
   have q3698 := Oom.fuse_left _ _ _ _ _ _ q2481 (Oom.L q3667) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3699 := Oom.fuse_cancel _ _ _ _ _ _ q3698 q3685 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3700 := Oom.fuse_both _ _ _ _ _ _ q3699 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q3704 := fun (q3684 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q3300 → Oom.Miss true q1087 → Oom.Miss true q3646 → Oom.Miss true q3686 → False) (q3687 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q3685 (Oom.dot (Int.ofNat 1) (Oom.L q3667) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3685 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q3688 : Oom.Miss true q678)
     (q3689 : Oom.Miss true q1342) (q3690 : Oom.Miss true q3300) (q3691 : Oom.Miss true q1087) (q3692 : Oom.Miss true q3646) (q3693 : Oom.Miss true q3668) (q3694 : Oom.Miss true q1483) => have q3696 := (fun (q3695 : Oom.Miss true q3686) =>
     q3684 q3688 q3689 q3690 q3691 q3692 q3695 :); have q3703 := (fun (q3697 : Oom.Holds true q3686) => have q3701 := (Oom.fuse_pos _ _ _ _ _ _ q3700 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3693 q3697 :);
     (q3687 q3701 (@Oom.fuse_pos _ _ _ _ q3686 q1483 (@Oom.fuse_both _ _ _ _ _ q1482 (@Oom.fuse_cancel _ _ _ _ q1240 q1482 q2619 q3685 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 5))) (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3694 q3697) :) :); (Oom.pivot _ _ q3696 q3703 :)
   let q3706 := book₂ f + 1
   let q3707 := width (Fin q3706 × Fin q3706)
   let q3708 := Oom.L q3707
   let q3709 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3708 (Oom.dot (Int.ofNat 1) q3685 Oom.dotZ))
   have q3720 := Oom.fuse_right _ _ _ _ _ _ q1501 q3685 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3721 := Oom.fuse_cancel _ _ _ _ _ _ q3720 q3708 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3722 := Oom.fuse_both _ _ _ _ _ _ q3721 Oom.dotU (Int.ofNat 3) (Int.ofNat 1) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q3725 := fun (q3705 : Oom.Miss false q3709 → False) (q3710 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q3300 → Oom.Miss true q1087 → Oom.Miss true q3646 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.ofNat 1) q3708 q1240)) → False) (q3711 : Oom.Miss true q678) (q3712 : Oom.Miss true q1342) (q3713 : Oom.Miss true q3300) (q3714 : Oom.Miss true q1087) (q3715 : Oom.Miss true q3646) (q3716 : Oom.Miss true q3686) =>
     have q3718 := (fun (q3717 : Oom.Miss false q3709) => q3705 q3717 :); have q3724 := (fun (q3719 : Oom.Holds false q3709) => have q3723 := (Oom.fuse_pos _ _ _ _ _ _ q3722 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q3716 q3719 :); (q3710 q3711 q3712 q3713 q3714 q3715 q3723 :) :); (Oom.pivot _ _ q3718 q3724 :)
   have q3726 := Oom.Laws.L_leRow _ _ (@Oom.eq_le q3707 _ (@width_prod _ _ _ _ (@instFinitePinFin q3706) (@instFinitePinFin q3706)))
   have q3727 := Oom.fuse_right _ _ _ _ _ _ q44 q3685 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q3728 := width (Fin q3706)
   let q3729 := Oom.L (q3728 + q3728)
   have q3730 := Oom.fuse_left _ _ _ _ _ _ q3727 q3729 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3731 := Oom.fuse_cancel _ _ _ _ _ _ q3730 q3708 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3732 := Oom.fuse_both _ _ _ _ _ _ q3731 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3733 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin q3706))
   have q3734 := Oom.fuse_cancel _ _ _ _ _ _ q50 q3685 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3735 := Oom.fuse_cancel _ _ _ _ _ _ q3734 (Oom.L (Nat.clog 2 q3706)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3736 := Oom.fuse_both _ _ _ _ _ _ q3735 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3737 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q3706)) (Oom.dot (Int.ofNat 1) q3685 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.add _ _))
   have q3738 := Oom.fuse_pos _ _ _ _ _ _ q3736 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3737
   have q3739 := Oom.fuse_left _ _ _ _ _ _ q3727 (Oom.L (Nat.clog 2 q3706)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3740 := Oom.fuse_cancel _ _ _ _ _ _ q3739 (Oom.L q3728) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3741 := Oom.fuse_both _ _ _ _ _ _ q3740 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3742 := Oom.fuse_neg _ _ _ _ _ _ q3741 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3738
   have q3743 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3728) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q3706)) Oom.dotZ)))) _ q3733 q3742
   have q3744 := Oom.fuse_cancel _ _ _ _ _ _ q3734 (Oom.L q3728) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3745 := Oom.fuse_both _ _ _ _ _ _ q3744 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3746 := Oom.fuse_pos _ _ _ _ _ _ q3745 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3743)
   have q3747 := Oom.fuse_left _ _ _ _ _ _ q3727 (Oom.L q3728) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3748 := Oom.fuse_cancel _ _ _ _ _ _ q3747 q3729 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3749 := Oom.fuse_both _ _ _ _ _ _ q3748 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3750 := Oom.fuse_neg _ _ _ _ _ _ q3749 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3746
   let q3751 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3729 (Oom.dot (Int.ofNat 1) (Oom.L q3728) Oom.dotZ))
   have q3752 := Oom.FM.Forward.lift2 (Oom.Miss false q3751) (Oom.Miss false q3751) _ (And.left (@Oom.Laws.L_add_up q3728 q3728 _ rfl)) q3750 q3750
   have q3753 := Oom.fuse_cancel _ _ _ _ _ _ q3734 q3729 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3754 := Oom.fuse_both _ _ _ _ _ _ q3753 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3755 := Oom.fuse_pos _ _ _ _ _ _ q3754 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3752)
   have q3756 := Oom.fuse_neg _ _ _ _ _ _ q3732 rfl rfl rfl false false q3755
   have q3757 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3708 (Oom.dot (Int.ofNat 1) q3729 Oom.dotZ)))) _ q3726 q3756
   let q3759 := Oom.L (q3642 + q3707)
   let q3760 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q3759 q1240)
   have q3771 := Oom.fuse_left _ _ _ _ _ _ q2481 q3643 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3772 := Oom.fuse_cancel _ _ _ _ _ _ q3771 q3759 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3773 := Oom.fuse_both _ _ _ _ _ _ q3772 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q3775 := Oom.fuse_left _ _ _ _ _ _ q2481 q3708 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3776 := Oom.fuse_cancel _ _ _ _ _ _ q3775 q3759 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3777 := Oom.fuse_both _ _ _ _ _ _ q3776 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q3780 := fun (q3758 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q3300 → Oom.Miss true q3760 → Oom.Miss true q1087 → False) (q3761 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3759
     (Oom.dot (Int.ofNat 1) q3643 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3759 (Oom.dot (Int.ofNat 1) q3708 Oom.dotZ))) → False) (q3762 : Oom.Miss true q678) (q3763 : Oom.Miss true q1342)
     (q3764 : Oom.Miss true q3300) (q3765 : Oom.Miss true q1087) (q3766 : Oom.Miss true q3646) (q3767 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q3708 q1240))) => have q3769 := (fun
     (q3768 : Oom.Miss true q3760) => q3758 q3762 q3763 q3764 q3768 q3765 :); have q3779 := (fun (q3770 : Oom.Holds true q3760) => have q3774 := (Oom.fuse_pos _ _ _ _ _ _ q3773 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q3766 q3770 :); have q3778 := (Oom.fuse_pos _ _ _ _ _ _ q3777 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3767 q3770 :); (q3761 q3774 q3778 :) :); (Oom.pivot _ _ q3769 q3779 :)
   let q3782 := width (Key ((Fin q5 × q3.Site × q3.Site ⊕ Bool × Fin q4 × q3.Site) ⊕ Bool × Fin c.k) (spool f) (book₂ f))
   let q3783 := Oom.L q3782
   let q3784 := Oom.dot (Int.ofNat 1) q3759 Oom.dotZ
   let q3785 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3783 q3784)
   have q3795 := Oom.fuse_right _ _ _ _ _ _ q1501 q3759 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3796 := Oom.fuse_cancel _ _ _ _ _ _ q3795 q3783 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3797 := Oom.fuse_both _ _ _ _ _ _ q3796 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q3800 := fun (q3781 : Oom.Miss false q3785 → False) (q3786 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q3300 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
     (Int.ofNat 1) q3783 q1240)) → Oom.Miss true q1087 → False) (q3787 : Oom.Miss true q678) (q3788 : Oom.Miss true q1342) (q3789 : Oom.Miss true q3300) (q3790 : Oom.Miss true q3760) (q3791 : Oom.Miss true q1087) => have q3793 := (fun
     (q3792 : Oom.Miss false q3785) => q3781 q3792 :); have q3799 := (fun (q3794 : Oom.Holds false q3785) => have q3798 := (Oom.fuse_pos _ _ _ _ _ _ q3797 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3790 q3794 :);
     (q3786 q3787 q3788 q3789 q3798 q3791 :) :); (Oom.pivot _ _ q3793 q3799 :)
   have q3801 := Oom.fuse_right _ _ _ _ _ _ q44 q3759 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q3802 := Oom.L (width ((((Fin q5 × q3.Site × q3.Site ⊕ Bool × Fin q4 × q3.Site) ⊕ Bool × Fin c.k → Fin q2627) × Signed (book₂ f)) × Fin q3706 × Fin q3706))
   have q3803 := Oom.fuse_left _ _ _ _ _ _ q3801 q3802 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3804 := Oom.fuse_cancel _ _ _ _ _ _ q3803 q3783 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3805 := Oom.fuse_both _ _ _ _ _ _ q3804 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3806 := @instFinitePinProd _ _ _ _ (@instFinitePinFin q3706) (@instFinitePinFin q3706)
   have q3807 := @instFinitePinProd _ _ _ _ q3090 (@Signed.instFinitePin (book₂ f))
   have q3808 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_prod _ _ _ _ q3807 q3806))
   have q3809 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3802 q3784)) q3808
   have q3810 := Oom.fuse_cancel _ _ _ _ _ _ q50 q3759 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3811 := Oom.fuse_cancel _ _ _ _ _ _ q3810 q3802 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3812 := Oom.fuse_both _ _ _ _ _ _ q3811 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3813 := Oom.fuse_pos _ _ _ _ _ _ q3812 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3809
   have q3814 := Oom.fuse_neg _ _ _ _ _ _ q3805 rfl rfl rfl false false q3813
   have q3815 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3783 (Oom.dot (Int.ofNat 1) q3802 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q3782 _ (@Oom.eq_le q3782 _ (@Key.bus_width _ _ _))) q3814
   let q3817 := Oom.L (Nat.card (Fin f.b) * q3782)
   let q3818 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q3817 q1086)
   have q3828 := Oom.fuse_left _ _ _ _ _ _ q3285 q3783 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3829 := Oom.fuse_cancel _ _ _ _ _ _ q3828 q3817 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3830 := Oom.fuse_both _ _ _ _ _ _ q3829 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q3834 := fun (q3816 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q3300 → Oom.Miss true q3818 → False) (q3819 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3817 (Oom.dot
     (Int.ofNat 1) q3783 q1378))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3817 Oom.dotZ)) → False) (q3820 : Oom.Miss true q678) (q3821 : Oom.Miss true q1342) (q3822 : Oom.Miss true q3300)
     (q3823 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q3783 q1240))) (q3824 : Oom.Miss true q1087) => have q3826 := (fun (q3825 : Oom.Miss true q3818) => q3816 q3820 q3821 q3822 q3825 :); have q3833 := (fun
     (q3827 : Oom.Holds true q3818) => have q3831 := (Oom.fuse_pos _ _ _ _ _ _ q3830 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3823 q3827 :); (q3819 q3831 (@Oom.fuse_pos _ _ _ _ q3818 q1087
     (@Oom.fuse_both _ _ _ _ _ q1086 (@Oom.fuse_cancel _ _ _ _ q1086 q1086 q2480 q3817 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q3824 q3827) :) :); (Oom.pivot _ _ q3826 q3833 :)
   let q3836 := Nat.card (Fin f.b → Key ((Fin q5 × q3.Site × q3.Site ⊕ Bool × Fin q4 × q3.Site) ⊕ Bool × Fin c.k) (spool f) (book₂ f))
   let q3837 := Nat.clog 2 q3836
   let q3838 := Oom.L q3837
   let q3839 := Oom.dot (Int.ofNat 1) q3817 Oom.dotZ
   let q3840 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3838 q3839)
   have q3849 := Oom.fuse_right _ _ _ _ _ _ q1500 q3817 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3850 := Oom.fuse_cancel _ _ _ _ _ _ q3849 q3838 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3851 := Oom.fuse_both _ _ _ _ _ _ q3850 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q3854 := fun (q3835 : Oom.Miss false q3840 → False) (q3841 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q3300 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q3838 q1086)) → False)
     (q3842 : Oom.Miss true q678) (q3843 : Oom.Miss true q1342) (q3844 : Oom.Miss true q3300) (q3845 : Oom.Miss true q3818) => have q3847 := (fun (q3846 : Oom.Miss false q3840) => q3835 q3846 :); have q3853 := (fun
     (q3848 : Oom.Holds false q3840) => have q3852 := (Oom.fuse_pos _ _ _ _ _ _ q3851 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3845 q3848 :); (q3841 q3842 q3843 q3844 q3852 :) :); (Oom.pivot _ _ q3847 q3853 :)
   have q3856 := @Key.bus_pin _ (@Finite.instSum _ _ q3325 q1574) (spool f) (book₂ f)
   have q3857 := @instFinitePinForall _ _ _ (@Finite.of_fintype (Slot f) (Fin.fintype f.b)) (fun (q3855 : Slot f) => q3856)
   have q3858 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (@Bus.card _ _ q3857))
   have q3859 := Oom.fuse_right _ _ _ _ _ _ q44 q3817 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q3860 := width (Fin f.b → Key ((Fin q5 × q3.Site × q3.Site ⊕ Bool × Fin q4 × q3.Site) ⊕ Bool × Fin c.k) (spool f) (book₂ f))
   let q3861 := Oom.L (Nat.clog 2 (2 ^ q3860))
   have q3862 := Oom.fuse_left _ _ _ _ _ _ q3859 q3861 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3863 := Oom.fuse_cancel _ _ _ _ _ _ q3862 q3838 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3864 := Oom.fuse_both _ _ _ _ _ _ q3863 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3865 := @Key.bus_pin _ (@Finite.instSum _ _ q1573 q1574) (spool f) (book₂ f)
   have q3866 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fun _ _ _ q1372 q3865))
   let q3867 := Oom.L q3860
   have q3868 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3867 q3839)) q3866
   have q3869 := Oom.fuse_cancel _ _ _ _ _ _ q50 q3817 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3870 := Oom.fuse_cancel _ _ _ _ _ _ q3869 q3867 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3871 := Oom.fuse_both _ _ _ _ _ _ q3870 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3872 := Oom.fuse_pos _ _ _ _ _ _ q3871 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3868
   have q3873 := Oom.fuse_left _ _ _ _ _ _ q3859 q3867 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3874 := Oom.fuse_cancel _ _ _ _ _ _ q3873 q3861 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3875 := Oom.fuse_both _ _ _ _ _ _ q3874 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3876 := Oom.fuse_neg _ _ _ _ _ _ q3875 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3872
   have q3877 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3861 (Oom.dot (Int.ofNat 1) q3867 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ q3860 (@Oom.eq_le _ q3860 (@Oom.C.two q3860))) q3876
   have q3878 := Oom.fuse_cancel _ _ _ _ _ _ q3869 q3861 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3879 := Oom.fuse_both _ _ _ _ _ _ q3878 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3880 := Oom.fuse_pos _ _ _ _ _ _ q3879 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3877)
   have q3881 := Oom.fuse_neg _ _ _ _ _ _ q3864 rfl rfl rfl false false q3880
   have q3882 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3838 (Oom.dot (Int.ofNat 1) q3861 Oom.dotZ)))) _ q3858 q3881
   let q3884 := Oom.L (q3295 + q3837)
   let q3885 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q3884 q1086)
   have q3894 := Oom.fuse_left _ _ _ _ _ _ q2480 q3296 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3895 := Oom.fuse_cancel _ _ _ _ _ _ q3894 q3884 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3896 := Oom.fuse_both _ _ _ _ _ _ q3895 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q3898 := Oom.fuse_left _ _ _ _ _ _ q2480 q3838 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3899 := Oom.fuse_cancel _ _ _ _ _ _ q3898 q3884 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3900 := Oom.fuse_both _ _ _ _ _ _ q3899 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q3903 := fun (q3883 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true q3885 → False) (q3886 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3884 (Oom.dot
     (Int.ofNat 1) q3296 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3884 (Oom.dot (Int.ofNat 1) q3838 Oom.dotZ))) → False) (q3887 : Oom.Miss true q678) (q3888 : Oom.Miss true q1342)
     (q3889 : Oom.Miss true q3300) (q3890 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q3838 q1086))) => have q3892 := (fun (q3891 : Oom.Miss true q3885) => q3883 q3887 q3888 q3891 :); have q3902 := (fun
     (q3893 : Oom.Holds true q3885) => have q3897 := (Oom.fuse_pos _ _ _ _ _ _ q3896 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3889 q3893 :); have q3901 := (Oom.fuse_pos _ _ _ _ _ _ q3900 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3890 q3893 :); (q3886 q3897 q3901 :) :); (Oom.pivot _ _ q3892 q3902 :)
   let q3905 := Nat.card ((Fin f.b → Key ((Fin q5 × q3.Site × q3.Site ⊕ Bool × Fin q4 × q3.Site) ⊕ Bool × Fin c.k) (spool f) (book₁ f)) × (Fin f.b → Key ((Fin q5 × q3.Site × q3.Site ⊕ Bool × Fin q4 × q3.Site) ⊕ Bool × Fin c.k) (spool f)
     (book₂ f)))
   let q3906 := Nat.clog 2 q3905
   let q3907 := Oom.L q3906
   let q3908 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3907 (Oom.dot (Int.ofNat 1) q3884 Oom.dotZ))
   have q3916 := Oom.fuse_right _ _ _ _ _ _ q1500 q3884 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3917 := Oom.fuse_cancel _ _ _ _ _ _ q3916 q3907 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3918 := Oom.fuse_both _ _ _ _ _ _ q3917 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3921 := fun (q3904 : Oom.Miss false q3908 → False) (q3909 : Oom.Miss true q678 → Oom.Miss true q1342 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q3907 q1086)) → False) (q3910 : Oom.Miss true q678)
     (q3911 : Oom.Miss true q1342) (q3912 : Oom.Miss true q3885) => have q3914 := (fun (q3913 : Oom.Miss false q3908) => q3904 q3913 :); have q3920 := (fun (q3915 : Oom.Holds false q3908) => have q3919 := (Oom.fuse_pos _ _ _ _ _ _ q3918
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3912 q3915 :); (q3909 q3910 q3911 q3919 :) :); (Oom.pivot _ _ q3914 q3920 :)
   have q3922 := Oom.Laws.L_leRow _ _ (@Oom.Push.cLog q3905 _ (@Oom.eq_le q3905 _ (@Nat.card_prod _ _)))
   have q3923 := Oom.fuse_right _ _ _ _ _ _ q44 q3884 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3924 := Oom.fuse_left _ _ _ _ _ _ q3923 (Oom.L (Nat.clog 2 (q3294 * q3836))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3925 := Oom.fuse_cancel _ _ _ _ _ _ q3924 q3907 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3926 := Oom.fuse_both _ _ _ _ _ _ q3925 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3927 := Oom.fuse_cancel _ _ _ _ _ _ q50 q3884 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3928 := Oom.fuse_cancel _ _ _ _ _ _ q3927 (Oom.L (Nat.clog 2 (q3294 * q3836))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3929 := Oom.fuse_both _ _ _ _ _ _ q3928 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3930 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (q3294 * q3836))) (Oom.dot (Int.ofNat 1) q3884 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.mul q3294 q3836))
   have q3931 := Oom.fuse_pos _ _ _ _ _ _ q3929 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3930
   have q3932 := Oom.fuse_neg _ _ _ _ _ _ q3926 rfl rfl rfl false false q3931
   have q3933 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3907 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (q3294 * q3836))) Oom.dotZ)))) _ q3922 q3932
   let q3935 := Oom.L (Nat.clog 2 (Nat.card (Perm f)) + q3906)
   let q3936 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3935 q1086)
   have q3944 := Oom.fuse_left _ _ _ _ _ _ q2480 q1339 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3945 := Oom.fuse_cancel _ _ _ _ _ _ q3944 q3935 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3946 := Oom.fuse_both _ _ _ _ _ _ q3945 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3948 := Oom.fuse_left _ _ _ _ _ _ q2480 q3907 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3949 := Oom.fuse_cancel _ _ _ _ _ _ q3948 q3935 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3950 := Oom.fuse_both _ _ _ _ _ _ q3949 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3953 := fun (q3934 : Oom.Miss true q3936 → Oom.Miss true q678 → False) (q3937 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3935 (Oom.dot (Int.ofNat 1) q1339 Oom.dotZ))) → Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3935 (Oom.dot (Int.ofNat 1) q3907 Oom.dotZ))) → False) (q3938 : Oom.Miss true q678) (q3939 : Oom.Miss true q1342) (q3940 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.ofNat 1) q3907 q1086))) => have q3942 := (fun (q3941 : Oom.Miss true q3936) => q3934 q3941 q3938 :); have q3952 := (fun (q3943 : Oom.Holds true q3936) => have q3947 := (Oom.fuse_pos _ _ _ _ _ _ q3946 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3939 q3943 :); have q3951 := (Oom.fuse_pos _ _ _ _ _ _ q3950 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3940 q3943 :); (q3937 q3947 q3951 :) :);
     (Oom.pivot _ _ q3942 q3952 :)
   let q3955 := Oom.L q6
   let q3956 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3955 (Oom.dot (Int.ofNat 1) q3935 Oom.dotZ))
   have q3963 := Oom.fuse_right _ _ _ _ _ _ q1500 q3935 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3964 := Oom.fuse_cancel _ _ _ _ _ _ q3963 q3955 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3965 := Oom.fuse_both _ _ _ _ _ _ q3964 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3968 := fun (q3954 : Oom.Miss false q3956 → False) (q3957 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3955 q1086)) → Oom.Miss true q678 → False) (q3958 : Oom.Miss true q3936)
     (q3959 : Oom.Miss true q678) => have q3961 := (fun (q3960 : Oom.Miss false q3956) => q3954 q3960 :); have q3967 := (fun (q3962 : Oom.Holds false q3956) => have q3966 := (Oom.fuse_pos _ _ _ _ _ _ q3965 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3958 q3962 :); (q3957 q3966 q3959 :) :); (Oom.pivot _ _ q3961 q3967 :)
   have q3969 := Nat.card_prod (Perm f) ((Fin f.b → Key ((Fin q5 × q3.Site × q3.Site ⊕ Bool × Fin q4 × q3.Site) ⊕ Bool × Fin c.k) (spool f) (book₁ f)) × (Fin f.b → Key
     ((Fin q5 × q3.Site × q3.Site ⊕ Bool × Fin q4 × q3.Site) ⊕ Bool × Fin c.k) (spool f) (book₂ f)))
   have q3970 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ q3969))
   have q3971 := Oom.fuse_right _ _ _ _ _ _ q44 q3935 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3972 := Oom.fuse_left _ _ _ _ _ _ q3971 (Oom.L (Nat.clog 2 (Nat.card (Perm f) * q3905))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3973 := Oom.fuse_cancel _ _ _ _ _ _ q3972 q3955 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3974 := Oom.fuse_both _ _ _ _ _ _ q3973 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3975 := Oom.fuse_cancel _ _ _ _ _ _ q50 q3935 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3976 := Oom.fuse_cancel _ _ _ _ _ _ q3975 (Oom.L (Nat.clog 2 (Nat.card (Perm f) * q3905))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3977 := Oom.fuse_both _ _ _ _ _ _ q3976 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3978 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (Nat.card (Perm f) * q3905))) (Oom.dot (Int.ofNat 1) q3935 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ q3905))
   have q3979 := Oom.fuse_pos _ _ _ _ _ _ q3977 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3978
   have q3980 := Oom.fuse_neg _ _ _ _ _ _ q3974 rfl rfl rfl false false q3979
   have q3981 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3955 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (Nat.card (Perm f) * q3905))) Oom.dotZ)))) _ q3970 q3980
   let q3983 := Oom.L q7
   let q3984 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3983 q677)
   have q3990 := Oom.fuse_left _ _ _ _ _ _ q2479 q1082 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3991 := Oom.fuse_left _ _ _ _ _ _ q3990 q3955 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3992 := Oom.fuse_cancel _ _ _ _ _ _ q3991 q3983 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3993 := Oom.fuse_both _ _ _ _ _ _ q3992 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3998 := fun (q3982 : Oom.Miss true q3984 → False) (q3985 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3983 (Oom.dot (Int.ofNat 1) q3955 (Oom.dot (Int.ofNat 1) q1082 Oom.dotZ)))) → Oom.Miss false
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3983 Oom.dotZ)) → False) (q3986 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3955 q1086))) (q3987 : Oom.Miss true q678) => have q3996 := (fun
     (q3989 : Oom.Holds true q3984) => have q3994 := (Oom.fuse_pos _ _ _ _ _ _ q3993 rfl rfl rfl false _ q3986 q3989 :); (q3985 q3994 (@Oom.fuse_pos _ _ _ _ q3984 q678 (@Oom.fuse_both _ _ _ _ _ q677
     (@Oom.fuse_cancel _ _ _ _ q677 q677 q2479 q3983 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q3987 q3989) :) :);
     (Oom.pivot _ _ (fun (q3988 : Oom.Miss true q3984) => q3982 q3988) q3996 :)
   have q4002 := Oom.fuse_right _ _ _ _ _ _ q44 (Oom.V q9) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4003 := Oom.fuse_right _ _ _ _ _ _ q4002 q146 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q4004 := Oom.fuse_right _ _ _ _ _ _ q4003 q674 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4005 := Oom.fuse_left _ _ _ _ _ _ q4004 (Oom.L (Focus.hop f)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q4006 := Oom.fuse_cancel _ _ _ _ _ _ q4005 q3983 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4007 := Oom.fuse_both _ _ _ _ _ _ q4006 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q4008 := Oom.fuse_cancel _ _ _ _ _ _ q50 (Oom.V q9) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4009 := Oom.fuse_cancel _ _ _ _ _ _ q4008 q146 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q4010 := Oom.fuse_cancel _ _ _ _ _ _ q4009 q674 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4011 := Oom.fuse_cancel _ _ _ _ _ _ q4010 (Oom.L (Focus.hop f)) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q4012 := Oom.fuse_both _ _ _ _ _ _ q4011 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q4014 := Oom.L (f.b * f.w)
   have q4015 := Oom.eq_le _ (Focus.hop f) (@Eq.refl ℕ (f.b * f.w))
   have q4017 := fun (q4013 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Focus.hop f)) (Oom.dot (Int.negSucc 0) q4014 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q4015 (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q4014 _ _ _ rfl) q4013)
   let q4019 := Oom.L f.w
   have q4023 := fun (q4018 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q4014 (Oom.dot (Int.negSucc 0) q4019 (Oom.dot (Int.negSucc 0) (Oom.L f.b) Oom.dotZ))))) (q4020 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L f.b) Oom.dotZ))) (q4021 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q4019 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q4014 _ _ _ (@Oom.Order.step _ _ _ q4019 _ _ rfl) rfl) q4018) q4020 q4021
   have q4024 := Oom.fuse_left _ _ _ _ _ _ q4003 (Oom.L f.b) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4025 := Oom.fuse_right _ _ _ _ _ _ q4024 q674 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q4026 := Oom.fuse_left _ _ _ _ _ _ q4025 q4019 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q4027 := Oom.fuse_cancel _ _ _ _ _ _ q4026 q4014 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q4028 := Oom.fuse_both _ _ _ _ _ _ q4027 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q4029 := Oom.fuse_cancel _ _ _ _ _ _ q212 q146 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q4030 := Oom.fuse_left _ _ _ _ _ _ q4029 (Oom.L f.b) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4031 := Oom.fuse_cancel _ _ _ _ _ _ q4030 q674 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q4032 := Oom.fuse_cancel _ _ _ _ _ _ q4031 q4019 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q4033 := Oom.fuse_both _ _ _ _ _ _ q4032 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q4036 := fun (q4034 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L f.b) (Oom.dot (Int.negSucc 0) q1316 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.b_eq c f)))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1316 _ _ _ rfl) q4034)
   have q4038 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.binary c f))
   have q4040 := fun (q4037 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V f.d) q13))) => Oom.Laws.V_le _ _ q4038 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ q13 rfl) q4037)
   have q4041 := Oom.fuse_cancel _ _ _ _ _ _ q4008 (Oom.V f.d) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4042 := Oom.fuse_both _ _ _ _ _ _ q4041 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q4043 := Oom.fuse_pos _ _ _ _ _ _ q4042 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q4040)
   have q4044 := Oom.fuse_left _ _ _ _ _ _ q4002 (Oom.V f.d) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4045 := Oom.fuse_cancel _ _ _ _ _ _ q4044 q1316 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4046 := Oom.fuse_both _ _ _ _ _ _ q4045 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q4047 := Oom.fuse_neg _ _ _ _ _ _ q4046 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q4043
   have q4048 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1316 (Oom.dot (Int.negSucc 0) (Oom.V f.d) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ f.d))) q4047
   have q4049 := Oom.fuse_cancel _ _ _ _ _ _ q4008 q1316 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4050 := Oom.fuse_both _ _ _ _ _ _ q4049 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q4051 := Oom.fuse_pos _ _ _ _ _ _ q4050 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q4048)
   have q4052 := Oom.fuse_left _ _ _ _ _ _ q4002 q1316 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4053 := Oom.fuse_cancel _ _ _ _ _ _ q4052 (Oom.L f.b) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4054 := Oom.fuse_both _ _ _ _ _ _ q4053 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q4055 := Oom.fuse_neg _ _ _ _ _ _ q4054 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q4051
   have q4056 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q4036 q4055)
   have q4057 := Oom.fuse_cancel _ _ _ _ _ _ q4008 (Oom.L f.b) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4058 := Oom.fuse_both _ _ _ _ _ _ q4057 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q4059 := Oom.fuse_pos _ _ _ _ _ _ q4058 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q4056
   let q4061 := Oom.L q2367
   have q4063 := fun (q4060 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q4019 (Oom.dot (Int.negSucc 0) q4061 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.w_eq c f)))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q4061 q4019 _ _ rfl) q4060)
   have q4064 := Oom.fuse_right _ _ _ _ _ _ q44 q146 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q4065 := Oom.fuse_right _ _ _ _ _ _ q4064 q674 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4066 := Oom.fuse_left _ _ _ _ _ _ q4065 q4061 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4067 := Oom.fuse_cancel _ _ _ _ _ _ q4066 q4019 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q4068 := Oom.fuse_both _ _ _ _ _ _ q4067 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q4069 := Oom.fuse_cancel _ _ _ _ _ _ q50 q146 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q4070 := Oom.fuse_cancel _ _ _ _ _ _ q4069 q674 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4071 := Oom.fuse_cancel _ _ _ _ _ _ q4070 q4061 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4072 := Oom.fuse_both _ _ _ _ _ _ q4071 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q4074 := Oom.L q2206
   have q4078 := fun (q4073 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q4061 (Oom.dot (Int.negSucc 0) q4074 (Oom.dot (Int.negSucc 0) q775 Oom.dotZ))))) (q4075 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q775 Oom.dotZ))) (q4076 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q4074 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q4061 _ _ _
     (@Oom.Order.step _ _ q775 q4074 _ _ rfl) rfl) q4073) q4075 q4076
   have q4079 := Oom.fuse_left _ _ _ _ _ _ q4065 q775 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4080 := Oom.fuse_left _ _ _ _ _ _ q4079 q4074 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q4081 := Oom.fuse_cancel _ _ _ _ _ _ q4080 q4061 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q4082 := Oom.fuse_both _ _ _ _ _ _ q4081 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q4083 := Oom.fuse_left _ _ _ _ _ _ q4069 q674 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4084 := Oom.fuse_left _ _ _ _ _ _ q4083 q775 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4085 := Oom.fuse_cancel _ _ _ _ _ _ q4084 q4074 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q4086 := Oom.fuse_both _ _ _ _ _ _ q4085 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q4089 := fun (q4087 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q775 (Oom.dot (Int.negSucc 0) (Oom.L q9) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q4038 (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ q775 _ _ rfl) q4087)
   have q4090 := Oom.fuse_right _ _ _ _ _ _ q44 q674 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4091 := Oom.fuse_left _ _ _ _ _ _ q4090 (Oom.L q9) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4092 := Oom.fuse_cancel _ _ _ _ _ _ q4091 q775 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4093 := Oom.fuse_both _ _ _ _ _ _ q4092 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q4094 := Oom.fuse_cancel _ _ _ _ _ _ q50 q674 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4095 := Oom.fuse_cancel _ _ _ _ _ _ q4094 (Oom.L q9) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4096 := Oom.fuse_both _ _ _ _ _ _ q4095 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q4097 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q9) (Oom.dot (Int.negSucc 0) q674 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q9))
   have q4098 := Oom.fuse_pos _ _ _ _ _ _ q4096 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q4097
   have q4099 := Oom.fuse_neg _ _ _ _ _ _ q4093 rfl rfl rfl false false q4098
   have q4100 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q4089 q4099)
   have q4101 := Oom.fuse_cancel _ _ _ _ _ _ q4094 q775 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4102 := Oom.fuse_both _ _ _ _ _ _ q4101 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q4103 := Oom.fuse_pos _ _ _ _ _ _ q4102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q4100
   have q4104 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q2206) _ (shield_eq 104) (@Eq.refl Bool true)
   have q4105 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 104)
   have q4106 := Oom.fuse_right _ _ _ _ _ _ q4105 q146 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q4107 := Oom.fuse_left _ _ _ _ _ _ q4106 q746 (Int.negSucc 103) (Int.negSucc 0) rfl
   have q4108 := Oom.fuse_cancel _ _ _ _ _ _ q4107 q4074 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4109 := Oom.fuse_both _ _ _ _ _ _ q4108 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q4110 := Oom.fuse_neg _ _ _ _ _ _ q4109 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ q747 _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q768 q746 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ q747 (Oom.FM.Forward.lift1 _ _ q763 q773)))
   have q4111 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q4074 (Oom.dot (Int.negSucc 103) q746 Oom.dotZ)))) _ q4104 q4110
   have q4112 := Oom.fuse_pos _ _ _ _ _ _ q4086 rfl rfl rfl true _ q4103 (Oom.FM.Forward.toHolds _ _ q4111)
   have q4113 := Oom.fuse_neg _ _ _ _ _ _ q4082 rfl rfl rfl false false q4112
   have q4114 := Oom.fuse_right _ _ _ _ _ _ q50 q674 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4115 := Oom.fuse_cancel _ _ _ _ _ _ q4114 q775 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4116 := Oom.fuse_both _ _ _ _ _ _ q4115 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q4117 := Oom.fuse_both _ _ _ _ _ _ q797 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q4118 := Oom.fuse_pos _ _ _ _ _ _ q4117 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1432
   have q4119 := Oom.fuse_pos _ _ _ _ _ _ q4116 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4118 q4100
   let q4120 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q4061 q1088)
   have q4121 := Oom.FM.Forward.constImp (Oom.Miss false q4120) _ q4119
   have q4122 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q4123 := @Eq.refl ℤ (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999)
   have q4124 := Oom.fuse_right _ _ _ _ _ _ q4122 q25 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) q4123
   have q4125 := Oom.fuse_cancel _ _ _ _ _ _ q4124 q56 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q4126 := Oom.fuse_both _ _ _ _ _ _ q4125 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q4127 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q4128 := Oom.fuse_cancel _ _ _ _ _ _ q4127 q25 (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q4129 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q4130 := Oom.fuse_both _ _ _ _ _ _ q4128 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q4129
   have q4131 := Oom.fuse_pos _ _ _ _ _ _ q4130 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1219
   have q4132 := Oom.fuse_pos _ _ _ _ _ _ q4126 rfl rfl rfl false _ q4131 q1224
   have q4133 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q104 q114)
   have q4134 := Oom.fuse_right _ _ _ _ _ _ q470 q56 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
   have q4135 := Oom.fuse_cancel _ _ _ _ _ _ q4134 q86 (Int.negSucc 103999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q4136 := Oom.fuse_both _ _ _ _ _ _ q4135 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q4137 := Oom.fuse_pos _ _ _ _ _ _ q4136 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4132 q4133
   have q4138 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q134 q144)
   have q4139 := Oom.fuse_right _ _ _ _ _ _ q540 q86 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999) rfl
   have q4140 := Oom.fuse_cancel _ _ _ _ _ _ q4139 q116 (Int.negSucc 103999999999999999999) (Int.ofNat 1) rfl
   have q4141 := Oom.fuse_both _ _ _ _ _ _ q4140 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q4142 := Oom.fuse_pos _ _ _ _ _ _ q4141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4137 q4138
   have q4143 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q164 q174)
   have q4144 := Oom.fuse_right _ _ _ _ _ _ q620 q116 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999) rfl
   have q4145 := Oom.fuse_cancel _ _ _ _ _ _ q4144 q146 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q4146 := Oom.fuse_both _ _ _ _ _ _ q4145 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q4147 := Oom.fuse_pos _ _ _ _ _ _ q4146 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4142 q4143
   have q4148 := Oom.fuse_right _ _ _ _ _ _ q50 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q4149 := Oom.fuse_cancel _ _ _ _ _ _ q4148 q4074 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4150 := Oom.fuse_both _ _ _ _ _ _ q4149 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q4151 := Oom.fuse_pos _ _ _ _ _ _ q4150 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4147 (Oom.FM.Forward.toHolds _ _ q4111)
   have q4152 := Oom.FM.Forward.constImp (Oom.Miss false q4120) _ q4151
   have q4153 := Oom.FM.Forward.lift3 _ _ _ _ q4078 q4113 q4121 q4152
   have q4154 := Oom.fuse_pos _ _ _ _ _ _ q4072 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q4153)
   have q4155 := Oom.fuse_neg _ _ _ _ _ _ q4068 rfl rfl rfl false false q4154
   have q4156 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q4063 q4155)
   have q4157 := Oom.fuse_pos _ _ _ _ _ _ q4033 rfl rfl rfl true _ q4059 q4156
   have q4158 := Oom.fuse_neg _ _ _ _ _ _ q4028 rfl rfl rfl false false q4157
   have q4159 := Oom.fuse_cancel _ _ _ _ _ _ q2477 (Oom.L f.b) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4160 := Oom.fuse_both _ _ _ _ _ _ q4159 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q4161 := Oom.fuse_pos _ _ _ _ _ _ q1430 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor q9))
   have q4162 := Oom.fuse_pos _ _ _ _ _ _ q4160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4161 q4056
   let q4163 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q4014 q677)
   have q4164 := Oom.FM.Forward.constImp (Oom.Miss false q4163) _ q4162
   have q4165 := Oom.fuse_left _ _ _ _ _ _ q50 q146 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q4166 := Oom.fuse_cancel _ _ _ _ _ _ q4165 q674 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4167 := Oom.fuse_both _ _ _ _ _ _ q4166 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q4168 := Oom.fuse_pos _ _ _ _ _ _ q4167 rfl rfl rfl false _ q4147 q1432
   have q4169 := Oom.fuse_right _ _ _ _ _ _ q4148 q674 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4170 := Oom.fuse_cancel _ _ _ _ _ _ q4169 q4019 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4171 := Oom.fuse_both _ _ _ _ _ _ q4170 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q4172 := Oom.fuse_pos _ _ _ _ _ _ q4171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q4168 q4156
   have q4173 := Oom.FM.Forward.constImp (Oom.Miss false q4163) _ q4172
   have q4174 := Oom.FM.Forward.lift3 _ _ _ _ q4023 q4158 q4164 q4173
   have q4175 := Oom.fuse_cancel _ _ _ _ _ _ q4010 q4014 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4176 := Oom.fuse_both _ _ _ _ _ _ q4175 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q4177 := Oom.fuse_pos _ _ _ _ _ _ q4176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q4174)
   have q4178 := Oom.fuse_left _ _ _ _ _ _ q4004 q4014 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4179 := Oom.fuse_cancel _ _ _ _ _ _ q4178 (Oom.L (Focus.hop f)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q4180 := Oom.fuse_both _ _ _ _ _ _ q4179 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q4181 := Oom.fuse_neg _ _ _ _ _ _ q4180 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q4177
   have q4182 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q4017 q4181)
   have q4183 := Oom.fuse_pos _ _ _ _ _ _ q4012 rfl rfl rfl true _ Oom.miss_zero q4182
   have q4184 := Oom.fuse_neg _ _ _ _ _ _ q4007 rfl rfl rfl true true q4183
   have q4188 := fun (q4185 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3983 (Oom.dot (Int.ofNat 1) q3955 (Oom.dot (Int.ofNat 1) q1082 Oom.dotZ))))) (q4186 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q3983 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q7)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q3983 _ _ _ (@Oom.Order.step _ _ q1082 q3955 _ _ rfl) rfl) q4185) q4186
   have q4190 := @Eq.refl ℕ (Nat.clog 2 (Nat.card (Perm f)) + q3906)
   have q4196 := fun (q4193 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3817 (Oom.dot (Int.ofNat 1) q3783 q1378)))) (q4194 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q3817 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q3782 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q3817 _ _ _ (@Oom.Order.step _ _ q1237 q3783 _ q1378 rfl) rfl) q4193) q4194
   have q4199 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q3667 + 1)))
   have q4202 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q2693 + width (Signed (book₂ f))))
   have q4204 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q3536 + 1)))
   have q4208 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 2 + Nat.clog 2 (book₂ f)))
   have q4215 := fun (q4212 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3268 (Oom.dot (Int.ofNat 1) q3230 q1378)))) (q4213 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q3268 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q3229 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q3268 _ _ _ (@Oom.Order.step _ _ q1237 q3230 _ q1378 rfl) rfl) q4212) q4213
   have q4218 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q3093 + 1)))
   have q4222 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q2693 + width (Signed (book₁ f))))
   have q4224 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q2942 + 1)))
   have q4227 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 2 + Nat.clog 2 (book₁ f)))
   have q4234 := fun (q4231 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2664 (Oom.dot (Int.ofNat 1) q2628 (Oom.dot (Int.ofNat 1) q1521 Oom.dotZ))))) (q4232 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q2664 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q1520 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2664 _ _ _ (@Oom.Order.step _ _ q1521 q2628 _ _ rfl) rfl) q4231) q4232
   have q4236 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q2567 + 1)))
   have q4247 := Oom.fuse_cancel _ _ _ _ _ _ q1070 q1004 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4248 := Oom.fuse_both _ _ _ _ _ _ q4247 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q4249 := Oom.fuse_neg _ _ _ _ _ _ q4248 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1077
   have q4250 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1004 q1079))) _ (Oom.Laws.L_leRow _ _ (Scale.dS_upper c)) q4249
   have q4252 := Oom.fuse_right _ _ _ _ _ _ q44 q86 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4253 := Oom.fuse_left _ _ _ _ _ _ q4252 (Oom.L (2 ^ c.R)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q4254 := Oom.fuse_cancel _ _ _ _ _ _ q4253 q975 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4255 := Oom.fuse_both _ _ _ _ _ _ q4254 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q4256 := Oom.fuse_cancel _ _ _ _ _ _ q50 q86 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q4257 := Oom.fuse_cancel _ _ _ _ _ _ q4256 (Oom.L (2 ^ c.R)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q4258 := Oom.fuse_both _ _ _ _ _ _ q4257 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q4259 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R)) (Oom.dot (Int.ofNat 1) q86 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R)))
   have q4260 := Oom.fuse_pos _ _ _ _ _ _ q4258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q4259
   have q4261 := Oom.fuse_neg _ _ _ _ _ _ q4255 rfl rfl rfl false false q4260
   have q4262 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q975 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Scale.R_upper c)) q4261
   have q4263 := Oom.fuse_cancel _ _ _ _ _ _ q1199 q947 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q4264 := Oom.fuse_both _ _ _ _ _ _ q4263 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q4265 := Oom.fuse_neg _ _ _ _ _ _ q4264 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1205
   have q4266 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q947 q1207))) _ (Oom.Laws.L_leRow _ _ (Scale.R0_upper c)) q4265
   have q4275 := fun (q1 : Nat.lt (Focus.hop f) q7) => have q4001 := (fun (q3999 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3983 (Oom.dot (Int.negSucc 0) (Oom.L (Focus.hop f)) Oom.dotZ)))) => And.left
     (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q3983 _ _ rfl) q3999) :); have q4189 := (Oom.combine _ _ _ q3998 (Oom.FM.Forward.lift1 _ _ q4001 q4184) q4188 :); have q4191 := (Oom.combine _ _ _ q3953
     (Oom.combine _ _ _ q3968 q3981 q4189) (And.left (Oom.Laws.L_add_up _ _ _ q4190)) :); have q4192 := (Oom.combine _ _ _ q3903 (Oom.combine _ _ _ q3921 q3933 q4191) (And.left (@Oom.Laws.L_add_up q3295 q3837 _ rfl)) :);
     have q4197 := (Oom.combine _ _ _ q3834 (Oom.combine _ _ _ q3854 q3882 q4192) q4196 :); have q4198 := (Oom.combine _ _ _ q3780 (Oom.combine _ _ _ q3800 q3815 q4197) (And.left (@Oom.Laws.L_add_up q3642 q3707 _ rfl)) :);
     have q4200 := (Oom.combine _ _ _ q3704 (Oom.combine _ _ _ q3725 q3757 q4198) q4199 :); have q4201 := (Oom.combine _ _ _ q3683 q4200 (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q3667)) :); have q4203 := (Oom.combine _ _ _ q3640
     (Oom.combine _ _ _ q3664 q3665 q4201) (And.left q4202) :); have q4205 := (Oom.combine _ _ _ q3582 (Oom.combine _ _ _ q3605 q3616 q4203) q4204 :); have q4206 := (Oom.combine _ _ _ q3558 q4205 (Oom.Laws.L_max_up _ _ _
     (@Eq.refl ℕ q3536)) :); have q4207 := (Oom.combine _ _ _ q3534 (@Oom.Laws.L_leRow q3513 _ (@Oom.C.mul _ _)) q4206 :); have q4209 := (Oom.combine _ _ _ q3474 q3485 (Oom.combine _ _ _ q3511 q4207 (And.left q4208)) :);
     have q4210 := (Oom.combine _ _ _ q3450 q4209 (And.left (@Oom.Laws.L_add_up q2332 q3354 _ rfl)) :); have q4211 := (Oom.combine _ _ _ q3320 q3352 (Oom.combine _ _ _ q3379 q3425 q4210) :); have q4216 := (Oom.combine _ _ _ q3253 q3266
     (Oom.combine _ _ _ q3292 q4211 q4215) :); have q4217 := (Oom.combine _ _ _ q3227 q4216 (And.left (@Oom.Laws.L_add_up q3062 q3142 _ rfl)) :); have q4219 := (Oom.combine _ _ _ q3139 (Oom.combine _ _ _ q3166 q3198 q4217) q4218 :);
     have q4220 := (Oom.combine _ _ _ q3113 q4219 (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q3093)) :); have q4221 := (Oom.combine _ _ _ q3087 (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q3091)) q4220 :); have q4223 := (Oom.combine _ _ _ q3020 q3031
     (Oom.combine _ _ _ q3060 q4221 (And.left q4222)) :); have q4225 := (Oom.combine _ _ _ q2969 (Oom.combine _ _ _ q2995 q4223 q4224) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q2942)) :); have q4226 := (Oom.combine _ _ _ q2940
     (@Oom.Laws.L_leRow q2917 _ (@Oom.C.mul _ _)) q4225 :); have q4228 := (Oom.combine _ _ _ q2874 q2885 (Oom.combine _ _ _ q2915 q4226 (And.left q4227)) :); have q4229 := (Oom.combine _ _ _ q2849 q4228 (And.left
     (@Oom.Laws.L_add_up q2332 q2748 _ rfl)) :); have q4230 := (Oom.combine _ _ _ q2737 q2746 (Oom.combine _ _ _ q2773 q2821 q4229) :); have q4235 := (Oom.combine _ _ _ q2691 (Oom.combine _ _ _ q2717 q2718 q4230) q4234 :);
     have q4237 := (Oom.combine _ _ _ q2625 (Oom.combine _ _ _ q2650 q2662 q4235) q4236 :); have q4238 := (Oom.combine _ _ _ q2595 q4237 (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q2567)) :); have q4239 := (Oom.combine _ _ _ q2518 q2529
     (Oom.combine _ _ _ q2556 q2565 q4238) :); have q4240 := (Oom.combine _ _ _ q2492 q4239 (And.left (@Oom.Laws.L_add_up q2332 q2379 _ rfl)) :); have q4241 := (Oom.combine _ _ _ q2364 q2377 (Oom.combine _ _ _ q2407 q2456 q4240) :);
     have q4242 := (Oom.combine _ _ _ q2235 q2292 (Oom.combine _ _ _ q2329 (And.left q2330) q4241) :); have q4243 := (Oom.combine _ _ _ q1922 q2174 (Oom.combine _ _ _ q2203 q2204 q4242) :); have q4244 := (Oom.combine _ _ _ q1517 q1518
     (Oom.combine _ _ _ q1569 q1893 q4243) :); have q4245 := (Oom.combine _ _ _ q1308 q1337 (Oom.combine _ _ _ q1364 q1479 q4244) :); have q4246 := (Oom.combine _ _ _ q1152 (Oom.FM.Forward.lift2 _ _ _ q1158 q1218 q1235) q4245 :);
     have q4251 := (Oom.combine _ _ _ q1030 (Oom.combine _ _ _ q1067 q1080 q4246) q4250 :); have q4267 := (Oom.combine _ _ _ q973 (Oom.combine _ _ _ q1002 q4251 q4262) q4266 :); have q4268 := (Oom.combine _ _ _ q933
     (Oom.FM.Forward.lift1 _ _ q936 q945) q4267 :); have q4269 := (Oom.combine _ _ _ q744 q804 (Oom.combine _ _ _ q897 q908 q4268) :); have q4270 := (Oom.combine _ _ _ q672 (Oom.FM.Forward.lift1 _ _ q164 q174) q4269 :);
     have q4271 := (Oom.combine _ _ _ q594 (Oom.FM.Forward.lift1 _ _ q134 q144) q4270 :); have q4272 := (Oom.combine _ _ _ q518 (Oom.FM.Forward.lift1 _ _ q104 q114) q4271 :); have q4273 := (Oom.combine _ _ _ q443
     (Oom.FM.Forward.lift1 _ _ q74 q84) q4272 :); have q4274 := (Oom.combine _ _ _ q365 (Oom.FM.Forward.lift1 _ _ q43 q54) q4273 :); (Oom.combine _ _ _ q23 q303 q4274 :)
   exact Nat.le_of_not_gt q4275)

-- Mix over the two books and permutation.
theorem price (s : BoxScore f) :
    Paid (boxView g.layout f) (g.coeff f s)
      (2 * (g.layout.M : ℝ) * c.k * g.layout.capacity f + 128 * f.hop +
        toll c * (ticks s.meter : ℝ) - s.room.val * (f.hop : ℝ)) := by
  have h := Paid.mix _
    (fun p : Perm f × g.Book₁ f × g.Book₂ f =>
      g.insert_price f p.1 p.2.1 p.2.2 s)
    0 _ (by positivity) (rad g f)
  simp only [Fintype.sum_prod_type] at h
  apply h.mono
  unfold purse
  linarith [tax g f]

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Data
