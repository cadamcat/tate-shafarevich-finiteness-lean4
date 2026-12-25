-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Sparse

/-!
# Masked bit transport

Per slot, pack live bits into chunks. Calls required:
live bit mass / hop plus an additive constant. We specialize
to our link families.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp
open scoped Classical

namespace Data
open Mail

variable {c : Scale} (g : Data c) (f : Focus c)

abbrev Bit := g.Track × Fin (spool f)

abbrev Packet := (g.Bit f → Prop) × (g.Bit f → Bool)

abbrev Bundle := Slot f → g.Packet f

def Agree (x y : g.Packet f) : Prop := ∀ i, x.1 i → x.2 i = y.2 i

def masked (x : g.Packet f) (i) := if x.1 i then x.2 i else false

def activeBundle (X : g.Bundle f) (p : Address f) :=
  active (pop (X p.2).1) f.w p.1

variable [PairAPI]

/-- Each side compacts the mask into a prefix; chunk the result.
Batch index before packing addresses: chunk's position within slot. -/
def chunks (x : g.Packet f) : Batch c → Bits f.w :=
  let packed := pack x.1 (fun i => g.masked f x i)
  fun j b =>
    if h : (finProdFinEquiv (j, b)).val < Nat.card (g.Bit f) then
      packed ⟨_, h⟩
    else false

set_option maxHeartbeats 4000000 in
lemma chunks_gates :
    Gates (g.chunks f) (f.w * c.S ^ ⌜10000⌝) := by
  unfold chunks; (suffices q0 : ((OfNat.ofNat (nat_lit 0) + tally fun (i : Bit g f) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * width Bool) + compactCost
                    (Bit g f) Bool + tally fun (i : Batch c) => tally fun (i_1 : Fin f.w) => if h : Fin.val (n := count c * f.w) (DFunLike.coe (F := Fin (count c) × Fin f.w ≃ Fin (count c * f.w)) (β := fun (x : Fin (count c) × Fin f.w) =>
                    Fin (count c * f.w)) finProdFinEquiv (i, i_1)) < Nat.card (Bit g f) then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)) ≤ f.w * c.S ^ shield (OfNat.ofNat (nat_lit 10000)) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     have q1 := @Cost.fst _ _ _ _ _ _ _ (fun s => s) (@Cost.own (Packet g f) instBusProd)
                     have q2 := @Finite.of_fintype (Base.Rung g.toBase) (Fin.fintype g.F.m)
                     have q3 := @Finite.instProd _ _ q2 (@Euc.Frame.finite c.k g.F)
                     have q4 := @Finite.of_fintype (Fin (spool f)) (Fin.fintype (spool f))
                     have q6 := @Cost.snd _ _ _ _ _ _ _ (fun s => s) (@Cost.own (Packet g f) instBusProd)
                     have q7 := @Cost.const (Packet g f) Bool instBusBool (Deck.own (Packet g f)) false
                     have q9 := fun (q5 : Bit g f) => @Cost.itePin _ _ _ _ _ _ _ _ _ _ _ instFinitePinBool (Cost.eval q1 q5) (Cost.eval q6 q5) q7
                     have q10 := @Cost.lam _ _ _ (@Finite.instProd _ _ q3 q4) _ _ (fun s i => masked g f s i) _ q9
                     have q11 := @pack_gates _ _ (@Finite.instProd _ _ q3 q4) qi1 _ instFinitePinBool
                     have q12 := @Finite.of_fintype (Batch c) (Fin.fintype (count c))
                     have q17 := @Finite.instProd _ _ q3 q4
                     have q18 := @Cost.last (Packet g f) (Fin (Nat.card (Bit g f)) → Bool) instBusForall (Deck.own (Packet g f)) (fun s => pack s.1 fun i => masked g f s i)
                     have q21 := @Cost.const (Packet g f) Bool instBusBool (Deck.add (Deck.own (Packet g f)) fun s => pack s.1 fun i => masked g f s i) false
                     have q25 := fun (q13 : Batch c) => have q23 : (∀ (q14 : Fin f.w), Cost (Deck.add (Deck.own (Packet g f)) fun s => pack s.1 fun i => masked g f s i) (fun s => if h : (DFunLike.coe finProdFinEquiv
                                                          (q13, q14)).val < Nat.card (Bit g f) then pack s.1 (fun i => masked g f s i) ⟨(DFunLike.coe finProdFinEquiv (q13, q14)).val, h⟩ else false) (if h : (DFunLike.coe finProdFinEquiv
                                                          (q13, q14)).val < Nat.card (Bit g f) then 0 else 0)) := (fun (q14 : Fin f.w) => let q16 := ((DFunLike.coe finProdFinEquiv (q13, q14)).val :); have q19 := (fun (q15 : q16 < Nat.card
                       (Bit g f)) => Cost.eval q18 (⟨q16, q15⟩) :); (Cost.staticD _ _ _ _ _ q19 (fun (q20 : ¬q16 < Nat.card (Bit g f)) => q21) :) :); (@Cost.lam _ _ _ (@Finite.of_fintype (Fin f.w) (Fin.fintype f.w)) _ _ _ _ q23 :)
                     have q26 := Cost.bind (Cost.map (Cost.pair q1 q10) q11) (@Cost.lam _ _ _ q12 _ _ _ _ q25)
                     exact Cost.le q26 q0)); (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := f.w * c.S ^ shield 10000
                                              let q3 := g.F
                                              let q4 := q3.m
                                              have q5 := @Finite.instProd _ _ (@Finite.of_fintype (Fin q4) (Fin.fintype q4)) (@Euc.Frame.finite c.k q3)
                                              have q6 := @Finite.of_fintype (Fin (spool f)) (Fin.fintype (spool f))
                                              have q7 := @Finite.instProd _ _ q5 q6
                                              let q8 := tally fun (i : (Fin q4 × q3.Site) × Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * width Bool
                                              let q9 := 0 + q8
                                              let q10 := compactCost ((Fin q4 × q3.Site) × Fin (spool f)) Bool
                                              let q11 := q9 + q10
                                              have q12 := @Finite.of_fintype (Fin (count c)) (Fin.fintype (count c))
                                              have q13 := @Finite.of_fintype (Fin f.w) (Fin.fintype f.w)
                                              let q14 := Nat.card ((Fin q4 × q3.Site) × Fin (spool f))
                                              let q15 := tally fun (i : Fin (count c)) => tally fun (i_1 : Fin f.w) => if h : (DFunLike.coe finProdFinEquiv (i, i_1)).val < q14 then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)
                                              let q16 := q11 + q15
                                              let q18 := Oom.V f.bits
                                              let q19 := Oom.dot (Int.ofNat 1) q18 Oom.dotZ
                                              let q20 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) Oom.dotU q19
                                              let q22 := Oom.dot (Int.negSucc 0) q18 Oom.dotZ
                                              have q25 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 105000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000)
                                              have q26 := Oom.fuse_cancel _ _ _ _ _ _ q25 q18 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q27 := @Eq.refl ℤ (Int.negSucc 105000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999)
                                              have q28 := Oom.fuse_both _ _ _ _ _ _ q26 Oom.dotU (Int.negSucc 104000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999)
                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q27
                                              have q32 := fun (q17 : Oom.Miss false q20 → False) (q21 : Oom.Miss true (Oom.dot
                                                (Int.negSucc 104000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999) Oom.dotU q22) → False) => have q30 := (fun (q24 : Oom.Holds false q20) =>
                                                have q29 := (Oom.fuse_pos _ _ _ _ _ _ q28 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q24 :); (q21 q29 :) :);
                                                (Oom.pivot _ _ (fun (q23 : Oom.Miss false q20) => q17 q23) q30 :)
                                              let q34 := Oom.V c.M
                                              let q35 := Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) q34 Oom.dotZ)
                                              have q40 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                              have q41 := Oom.fuse_left _ _ _ _ _ _ q40 q18 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 q34 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q43 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                              have q44 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999)
                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q43
                                              have q48 := fun (q33 : Oom.Miss false q35 → False) (q36 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q34 q19)) → False) (q37 : Oom.Miss false q20) => have q46 := (fun (q39 : Oom.Holds false q35) =>
                                                have q45 := (Oom.fuse_pos _ _ _ _ _ _ q44 rfl rfl rfl false _ q37 q39 :); (q36 q45 :) :); (Oom.pivot _ _ (fun (q38 : Oom.Miss false q35) => q33 q38) q46 :)
                                              have q51 := fun (q49 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q34 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q34 _ _ rfl) q49)
                                              have q52 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                              have q53 := Oom.fuse_left _ _ _ _ _ _ q52 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q54 := Oom.fuse_cancel _ _ _ _ _ _ q53 q34 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                              have q56 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                              have q57 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q56)
                                              have q58 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                              have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                              have q61 := Oom.fuse_pos _ _ _ _ _ _ q60 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q57
                                              have q62 := Oom.fuse_neg _ _ _ _ _ _ q55 rfl rfl rfl false false q61
                                              let q64 := Oom.V c.R0
                                              let q65 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q64 (Oom.dot (Int.negSucc 999999999999999999) q34 Oom.dotZ))
                                              have q70 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                              have q71 := Oom.fuse_left _ _ _ _ _ _ q70 q18 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q72 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                              have q73 := Oom.fuse_right _ _ _ _ _ _ q71 q34 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q72
                                              have q74 := Oom.fuse_cancel _ _ _ _ _ _ q73 q64 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q75 := Oom.fuse_both _ _ _ _ _ _ q74 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q79 := fun (q63 : Oom.Miss false q65 → False) (q66 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999) q64 q19)) → False) (q67 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q34 q19))) => have q77 := (fun (q69 : Oom.Holds false q65) =>
                                                have q76 := (Oom.fuse_pos _ _ _ _ _ _ q75 rfl rfl rfl false _ q67 q69 :); (q66 q76 :) :); (Oom.pivot _ _ (fun (q68 : Oom.Miss false q65) => q63 q68) q77 :)
                                              have q82 := fun (q80 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q64 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.M)) Oom.dotZ)))) =>
                                                Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q64 _ _ rfl) q80)
                                              have q83 := Oom.fuse_right _ _ _ _ _ _ q52 q34 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                              have q84 := Oom.fuse_left _ _ _ _ _ _ q83 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q64 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q87 := Oom.fuse_cancel _ _ _ _ _ _ q58 q34 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                              have q88 := Oom.fuse_cancel _ _ _ _ _ _ q87 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q90 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.M)) (Oom.dot (Int.negSucc 999999999999999999) q34 Oom.dotZ)))
                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                              have q91 := Oom.fuse_pos _ _ _ _ _ _ q89 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q90
                                              have q92 := Oom.fuse_neg _ _ _ _ _ _ q86 rfl rfl rfl false false q91
                                              let q94 := Oom.V c.dS
                                              let q95 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q94 (Oom.dot (Int.negSucc 999999999999999999999999999999999999) q64 Oom.dotZ))
                                              have q100 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
                                              have q101 := Oom.fuse_left _ _ _ _ _ _ q100 q18 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q102 := Oom.fuse_right _ _ _ _ _ _ q101 q64 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                              have q103 := Oom.fuse_cancel _ _ _ _ _ _ q102 q94 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q108 := fun (q93 : Oom.Miss false q95 → False) (q96 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999) q94 q19)) → False) (q97 : Oom.Miss false
                                                (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999) q64 q19))) => have q106 := (fun (q99 : Oom.Holds false q95) =>
                                                have q105 := (Oom.fuse_pos _ _ _ _ _ _ q104 rfl rfl rfl false _ q97 q99 :); (q96 q105 :) :); (Oom.pivot _ _ (fun (q98 : Oom.Miss false q95) => q93 q98) q106 :)
                                              let q110 := Oom.V (shield 1000000000000000000 * c.R)
                                              have q112 := fun (q109 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q94 (Oom.dot (Int.negSucc 0) q110 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q110 q94 _ _ rfl) q109)
                                              have q113 := Oom.fuse_right _ _ _ _ _ _ q52 q64 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                              have q114 := Oom.fuse_left _ _ _ _ _ _ q113 q110 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q115 := Oom.fuse_cancel _ _ _ _ _ _ q114 q94 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q117 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                              have q118 := Oom.fuse_right _ _ _ _ _ _ q117 q64 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                              have q119 := Oom.fuse_left _ _ _ _ _ _ q118 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                              have q120 := Oom.fuse_cancel _ _ _ _ _ _ q119 q110 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q121 := Oom.fuse_both _ _ _ _ _ _ q120 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q124 := fun (q122 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.R0)) Oom.dotZ)))) =>
                                                Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q122)
                                              have q125 := Oom.fuse_right _ _ _ _ _ _ q52 q64 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                              have q126 := Oom.fuse_left _ _ _ _ _ _ q125 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q127 := Oom.fuse_cancel _ _ _ _ _ _ q126 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q129 := Oom.fuse_cancel _ _ _ _ _ _ q58 q64 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                              have q130 := Oom.fuse_cancel _ _ _ _ _ _ q129 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q131 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q132 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R0)) (Oom.dot (Int.negSucc 999999999999999999) q64 Oom.dotZ)))
                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                              have q133 := Oom.fuse_pos _ _ _ _ _ _ q131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q132
                                              have q134 := Oom.fuse_neg _ _ _ _ _ _ q128 rfl rfl rfl false false q133
                                              have q135 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q124 q134)
                                              have q136 := Oom.fuse_cancel _ _ _ _ _ _ q129 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q137 := Oom.fuse_both _ _ _ _ _ _ q136 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q138 := Oom.fuse_pos _ _ _ _ _ _ q137 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q135
                                              have q139 := Oom.fuse_neg _ _ _ _ _ _ q121 rfl rfl rfl false false q138
                                              have q140 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q110 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q139
                                              have q141 := Oom.fuse_cancel _ _ _ _ _ _ q58 q64 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                              have q142 := Oom.fuse_cancel _ _ _ _ _ _ q141 q110 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q143 := Oom.fuse_both _ _ _ _ _ _ q142 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q144 := Oom.fuse_pos _ _ _ _ _ _ q143 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q140)
                                              have q145 := Oom.fuse_neg _ _ _ _ _ _ q116 rfl rfl rfl false false q144
                                              let q147 := Oom.V c.S
                                              let q148 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q147 (Oom.dot (Int.negSucc 999999999999999999) q94 Oom.dotZ))
                                              have q153 := Oom.fuse_left _ _ _ _ _ _ q58 q18 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q154 := Oom.fuse_right _ _ _ _ _ _ q153 q94 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                                              have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 q147 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q160 := fun (q146 : Oom.Miss false q148 → False) (q149 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q147 q19)) → False) (q150 : Oom.Miss false (Oom.dot
                                                (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999) q94 q19))) => have q158 := (fun (q152 : Oom.Holds false q148) =>
                                                have q157 := (Oom.fuse_pos _ _ _ _ _ _ q156 rfl rfl rfl false _ q150 q152 :); (q149 q157 :) :); (Oom.pivot _ _ (fun (q151 : Oom.Miss false q148) => q146 q151) q158 :)
                                              have q163 := fun (q161 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q147 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dS)) Oom.dotZ)))) =>
                                                Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q147 _ _ rfl) q161)
                                              have q164 := Oom.fuse_right _ _ _ _ _ _ q52 q94 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                              have q165 := Oom.fuse_left _ _ _ _ _ _ q164 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q166 := Oom.fuse_cancel _ _ _ _ _ _ q165 q147 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q168 := Oom.fuse_cancel _ _ _ _ _ _ q58 q94 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                              have q169 := Oom.fuse_cancel _ _ _ _ _ _ q168 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q170 := Oom.fuse_both _ _ _ _ _ _ q169 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q171 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dS)) (Oom.dot (Int.negSucc 999999999999999999) q94 Oom.dotZ)))
                                                (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                              have q172 := Oom.fuse_pos _ _ _ _ _ _ q170 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q171
                                              have q173 := Oom.fuse_neg _ _ _ _ _ _ q167 rfl rfl rfl false false q172
                                              let q175 := Oom.L c.s
                                              let q176 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q175 (Oom.dot (Int.negSucc 0) q147 Oom.dotZ))
                                              have q181 := Oom.fuse_right _ _ _ _ _ _ q153 q147 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q182 := Oom.fuse_cancel _ _ _ _ _ _ q181 q175 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q187 := fun (q174 : Oom.Miss false q176 → False) (q177 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q175 q19)) → False) (q178 : Oom.Miss false (Oom.dot
                                                (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q147 q19))) => have q185 := (fun (q180 : Oom.Holds false q176) => have q184 := (Oom.fuse_pos _ _ _ _ _ _ q183 (@Eq.refl Bool true)
                                                (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q178 q180 :); (q177 q184 :) :); (Oom.pivot _ _ (fun (q179 : Oom.Miss false q176) => q174 q179) q185 :)
                                              let q189 := Oom.L (2 ^ c.S)
                                              have q191 := fun (q188 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q175 (Oom.dot (Int.negSucc 0) q189 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                                (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q189 q175 _ _ rfl) q188)
                                              have q192 := Oom.fuse_right _ _ _ _ _ _ q52 q147 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q193 := Oom.fuse_left _ _ _ _ _ _ q192 q189 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q194 := Oom.fuse_cancel _ _ _ _ _ _ q193 q175 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q195 := Oom.fuse_both _ _ _ _ _ _ q194 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q196 := Oom.fuse_cancel _ _ _ _ _ _ q58 q147 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q197 := Oom.fuse_cancel _ _ _ _ _ _ q196 q189 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q198 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q199 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
                                              have q200 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q189 (Oom.dot (Int.negSucc 0) q147 Oom.dotZ))) q199
                                              have q201 := Oom.fuse_pos _ _ _ _ _ _ q198 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q200
                                              have q202 := Oom.fuse_neg _ _ _ _ _ _ q195 rfl rfl rfl false false q201
                                              let q204 := Oom.L f.d
                                              let q205 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q204 (Oom.dot (Int.negSucc 0) q175 Oom.dotZ))
                                              have q210 := Oom.fuse_right _ _ _ _ _ _ q153 q175 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 q204 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q216 := fun (q203 : Oom.Miss false q205 → False) (q206 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q204 q19)) → False) (q207 : Oom.Miss false (Oom.dot
                                                (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q175 q19))) => have q214 := (fun (q209 : Oom.Holds false q205) => have q213 := (Oom.fuse_pos _ _ _ _ _ _ q212 (@Eq.refl Bool true)
                                                (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q207 q209 :); (q206 q213 :) :); (Oom.pivot _ _ (fun (q208 : Oom.Miss false q205) => q203 q208) q214 :)
                                              have q219 := fun (q217 : Oom.Miss false q205) => Oom.Laws.L_leRow _ _ (@Focus.d_low c f) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q175 q204 _ _ rfl) q217)
                                              have q220 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.binary c f))
                                              have q221 := Oom.fuse_right _ _ _ _ _ _ q52 q18 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q222 := Oom.fuse_left _ _ _ _ _ _ q221 (Oom.L (2 ^ f.bits) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q223 := Oom.fuse_cancel _ _ _ _ _ _ q222 q204 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q224 := Oom.fuse_both _ _ _ _ _ _ q223 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q225 := Oom.fuse_cancel _ _ _ _ _ _ q58 q18 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q226 := Oom.fuse_cancel _ _ _ _ _ _ q225 (Oom.L (2 ^ f.bits) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q227 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q228 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ f.bits :))
                                              have q229 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ f.bits)) q19) :) q228
                                              have q230 := Oom.fuse_pos _ _ _ _ _ _ q227 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q229
                                              have q231 := Oom.fuse_neg _ _ _ _ _ _ q224 rfl rfl rfl false false q230
                                              have q232 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q204 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ f.bits)) Oom.dotZ))) :) _ q220 q231
                                              have q233 := Oom.combine _ _ _ q187 (Oom.FM.Forward.lift1 _ _ q191 q202) (Oom.combine _ _ _ q216 q219 q232)
                                              have q234 := Oom.combine _ _ _ q160 (Oom.FM.Forward.lift1 _ _ q163 q173) q233
                                              have q235 := Oom.combine _ _ _ q108 (Oom.FM.Forward.lift1 _ _ q112 q145) q234
                                              have q236 := Oom.combine _ _ _ q79 (Oom.FM.Forward.lift1 _ _ q82 q92) q235
                                              have q237 := Oom.combine _ _ _ q48 (Oom.FM.Forward.lift1 _ _ q51 q62) q236
                                              let q240 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 9999999999999999999999999999999999998997999999999999999999) q34 Oom.dotZ)
                                              let q241 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 104000000000000009999999999999999999999999999999999999999999999999999999999) q34 q22)
                                              let q242 := Oom.dot (Int.ofNat 125013) Oom.dotU (Oom.dot (Int.negSucc 1249999999999999999999999999999999999874749999999999999999) q34 Oom.dotZ)
                                              let q243 := Oom.dot (Int.ofNat 333371) Oom.dotU (Oom.dot (Int.negSucc 3332999999999999999999999999999999999665999999999999999999) q34 Oom.dotZ)
                                              let q244 := Oom.dot (Int.ofNat 200023) Oom.dotU (Oom.dot (Int.negSucc 1999999999999999999999999999999999999799399999999999999999) q34 Oom.dotZ)
                                              have q248 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999998998000000000000000000)
                                                (Int.ofNat 9999999999999999999999999999999999998997999999999999999999999999999999999997)
                                              have q249 := Oom.fuse_cancel _ _ _ _ _ _ q248 q34 (Int.negSucc 9999999999999999999999999999999999998997999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q250 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999998997999999999999999999999999999999999996)
                                              have q251 := Oom.fuse_both _ _ _ _ _ _ q249 Oom.dotU (Int.ofNat 3) (Int.negSucc 999999999999999999) (Int.negSucc 0) q250
                                              have q253 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000010000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                              have q254 := Oom.fuse_left _ _ _ _ _ _ q253 q18 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q255 := Oom.fuse_cancel _ _ _ _ _ _ q254 q34 (Int.negSucc 104000000000000009999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q256 := @Eq.refl ℤ (Int.negSucc 104000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999)
                                              have q257 := Oom.fuse_both _ _ _ _ _ _ q255 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999)
                                                (Int.negSucc 104000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999) q256
                                              have q259 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1249999999999999999999999999999999999874750000000000000000)
                                                (Int.ofNat 1249999999999999999999999999999999999874749999999999999999999999999999874987)
                                              have q260 := Oom.fuse_cancel _ _ _ _ _ _ q259 q34 (Int.negSucc 1249999999999999999999999999999999999874749999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q261 := @Eq.refl ℤ (Int.negSucc 1249999999999999999999999999999999999874749999999999999999999999999999874986)
                                              have q262 := Oom.fuse_both _ _ _ _ _ _ q260 Oom.dotU (Int.ofNat 125013) (Int.negSucc 999999999999999999) (Int.negSucc 0) q261
                                              have q264 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3332999999999999999999999999999999999666000000000000000000)
                                                (Int.ofNat 3332999999999999999999999999999999999665999999999999999999999999999999666629)
                                              have q265 := Oom.fuse_cancel _ _ _ _ _ _ q264 q34 (Int.negSucc 3332999999999999999999999999999999999665999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q266 := @Eq.refl ℤ (Int.negSucc 3332999999999999999999999999999999999665999999999999999999999999999999666628)
                                              have q267 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.ofNat 333371) (Int.negSucc 999999999999999999) (Int.negSucc 0) q266
                                              have q269 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1999999999999999999999999999999999999799400000000000000000)
                                                (Int.ofNat 1999999999999999999999999999999999999799399999999999999999999999999999799977)
                                              have q270 := Oom.fuse_cancel _ _ _ _ _ _ q269 q34 (Int.negSucc 1999999999999999999999999999999999999799399999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q271 := @Eq.refl ℤ (Int.negSucc 1999999999999999999999999999999999999799399999999999999999999999999999799976)
                                              have q272 := Oom.fuse_both _ _ _ _ _ _ q270 Oom.dotU (Int.ofNat 200023) (Int.negSucc 999999999999999999) (Int.negSucc 0) q271
                                              have q274 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9998999999999999999999999999999999998997999999999999999999)
                                                (Int.ofNat 9998999999999999999999999999999999998997999999999999999998999999999998999880)
                                              have q275 := Oom.fuse_cancel _ _ _ _ _ _ q274 q34 (Int.negSucc 9998999999999999999999999999999999998997999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q276 := @Eq.refl ℤ (Int.negSucc 9998999999999999999999999999999999998997999999999999999998999999999998999879)
                                              have q277 := Oom.fuse_both _ _ _ _ _ _ q275 Oom.dotU (Int.ofNat 1000120) (Int.negSucc 999999999999999999) (Int.negSucc 0) q276
                                              have q281 := fun (q238 : Oom.Miss false q35 → False) (q239 : Oom.Miss true q240 → Oom.Miss true q241 → Oom.Miss true q242 → Oom.Miss true q243 → Oom.Miss true q244 → Oom.Miss true (Oom.dot
                                                (Int.ofNat 1000120) Oom.dotU (Oom.dot (Int.negSucc 9998999999999999999999999999999999998997999999999999999998) q34 Oom.dotZ)) → False) (q245 : Oom.Miss true (Oom.dot
                                                (Int.negSucc 104000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999) Oom.dotU q22)) => have q279 := (fun (q247 : Oom.Holds false q35) =>
                                                have q252 := (Oom.fuse_pos _ _ _ _ _ _ q251 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q247 :);
                                                have q258 := (Oom.fuse_pos _ _ _ _ _ _ q257 rfl rfl rfl true _ q245 q247 :); have q263 := (Oom.fuse_pos _ _ _ _ _ _ q262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _
                                                (Oom.miss_neg true (Int.negSucc 0) rfl) q247 :); have q268 := (Oom.fuse_pos _ _ _ _ _ _ q267 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
                                                (Int.negSucc 0) rfl) q247 :); have q273 := (Oom.fuse_pos _ _ _ _ _ _ q272 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q247 :);
                                                have q278 := (Oom.fuse_pos _ _ _ _ _ _ q277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q247 :);
                                                (q239 q252 q258 q263 q268 q273 q278 :) :); (Oom.pivot _ _ (fun (q246 : Oom.Miss false q35) => q238 q246) q279 :)
                                              let q283 := Oom.L c.M
                                              let q284 := Oom.dot (Int.ofNat 1000120) Oom.dotU (Oom.dot (Int.ofNat 1) q283 (Oom.dot (Int.negSucc 9998999999999999999999999999999999998997999999999999999999) q34 Oom.dotZ))
                                              have q295 := Oom.fuse_both _ _ _ _ _ _ q58 q34 (Int.ofNat 1) (Int.negSucc 9998999999999999999999999999999999998997999999999999999999)
                                                (Int.negSucc 9998999999999999999999999999999999998997999999999999999998) rfl
                                              have q296 := Oom.fuse_cancel _ _ _ _ _ _ q295 q283 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q297 := Oom.fuse_both _ _ _ _ _ _ q296 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000120) (Int.ofNat 1000120) (@Eq.refl ℤ (Int.ofNat 1000120))
                                              have q300 := fun (q282 : Oom.Miss true q240 → Oom.Miss true q241 → Oom.Miss true q242 → Oom.Miss true q284 → Oom.Miss true q243 → Oom.Miss true q244 → False) (q285 : Oom.Miss false (Oom.dot
                                                (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q283 (Oom.dot (Int.ofNat 1) q34 Oom.dotZ))) → False) (q286 : Oom.Miss true q240) (q287 : Oom.Miss true q241) (q288 : Oom.Miss true q242)
                                                (q289 : Oom.Miss true q243) (q290 : Oom.Miss true q244) (q291 : Oom.Miss true (Oom.dot (Int.ofNat 1000120) Oom.dotU (Oom.dot
                                                (Int.negSucc 9998999999999999999999999999999999998997999999999999999998) q34 Oom.dotZ))) => have q293 := (fun (q292 : Oom.Miss true q284) => q282 q286 q287 q288 q292 q289 q290 :);
                                                have q299 := (fun (q294 : Oom.Holds true q284) => have q298 := (Oom.fuse_pos _ _ _ _ _ _ q297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q291 q294 :);
                                                (q285 q298 :) :); (Oom.pivot _ _ q293 q299 :)
                                              let q303 := Oom.dot (Int.negSucc 9999999999999999999999999999999999998997) q64 Oom.dotZ
                                              let q304 := Oom.dot (Int.ofNat 3) Oom.dotU q303
                                              let q305 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 104000000000000009999999999999999999999999999999999999999) q64 q22)
                                              let q306 := Oom.dot (Int.ofNat 500052) Oom.dotU (Oom.dot (Int.negSucc 4999999999999999999999999999999999999498) q64 Oom.dotZ)
                                              let q307 := Oom.dot (Int.ofNat 1) q283 Oom.dotZ
                                              let q308 := Oom.dot (Int.ofNat 1000120) Oom.dotU (Oom.dot (Int.negSucc 9998999999999999999999999999999999998997) q64 q307)
                                              let q309 := Oom.dot (Int.ofNat 333371) Oom.dotU (Oom.dot (Int.negSucc 3332999999999999999999999999999999999665) q64 Oom.dotZ)
                                              have q318 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999998998) (Int.ofNat 1)
                                              have q319 := Oom.fuse_right _ _ _ _ _ _ q318 q34 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999998997999999999999999999) rfl
                                              have q320 := Oom.fuse_cancel _ _ _ _ _ _ q319 q64 (Int.negSucc 9999999999999999999999999999999999998997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q321 := Oom.fuse_both _ _ _ _ _ _ q320 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                              have q323 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000010000000000000000000000000000000000000000) (Int.ofNat 1)
                                              have q324 := Oom.fuse_left _ _ _ _ _ _ q323 q18 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q325 := @Eq.refl ℤ (Int.negSucc 104000000000000009999999999999999999999999999999999999999999999999999999999)
                                              have q326 := Oom.fuse_right _ _ _ _ _ _ q324 q34 (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000009999999999999999999999999999999999999999999999999999999999) q325
                                              have q327 := Oom.fuse_cancel _ _ _ _ _ _ q326 q64 (Int.negSucc 104000000000000009999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q328 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q330 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4999999999999999999999999999999999999499) (Int.ofNat 4)
                                              have q331 := Oom.fuse_right _ _ _ _ _ _ q330 q34 (Int.negSucc 999999999999999999) (Int.negSucc 1249999999999999999999999999999999999874749999999999999999) rfl
                                              have q332 := Oom.fuse_cancel _ _ _ _ _ _ q331 q64 (Int.negSucc 4999999999999999999999999999999999999498) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q333 := Oom.fuse_both _ _ _ _ _ _ q332 Oom.dotU (Int.ofNat 500052) (Int.ofNat 0) (Int.ofNat 125013) (@Eq.refl ℤ (Int.ofNat 500052))
                                              have q335 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9998999999999999999999999999999999998998) (Int.ofNat 1)
                                              have q336 := Oom.fuse_right _ _ _ _ _ _ q335 q34 (Int.negSucc 999999999999999999) (Int.negSucc 9998999999999999999999999999999999998997999999999999999999) rfl
                                              have q337 := Oom.fuse_left _ _ _ _ _ _ q336 q283 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q338 := Oom.fuse_cancel _ _ _ _ _ _ q337 q64 (Int.negSucc 9998999999999999999999999999999999998997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q339 := Oom.fuse_both _ _ _ _ _ _ q338 Oom.dotU (Int.ofNat 1000120) (Int.ofNat 0) (Int.ofNat 1000120) rfl
                                              have q341 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3332999999999999999999999999999999999666) (Int.ofNat 1)
                                              have q342 := Oom.fuse_right _ _ _ _ _ _ q341 q34 (Int.negSucc 999999999999999999) (Int.negSucc 3332999999999999999999999999999999999665999999999999999999) rfl
                                              have q343 := Oom.fuse_cancel _ _ _ _ _ _ q342 q64 (Int.negSucc 3332999999999999999999999999999999999665) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q344 := Oom.fuse_both _ _ _ _ _ _ q343 Oom.dotU (Int.ofNat 333371) (Int.ofNat 0) (Int.ofNat 333371) (@Eq.refl ℤ (Int.ofNat 333371))
                                              have q346 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999998997) (Int.ofNat 5)
                                              have q347 := Oom.fuse_right _ _ _ _ _ _ q346 q34 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999999999999999999999799399999999999999999) rfl
                                              have q348 := Oom.fuse_cancel _ _ _ _ _ _ q347 q64 (Int.negSucc 9999999999999999999999999999999999998996) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q349 := Oom.fuse_both _ _ _ _ _ _ q348 Oom.dotU (Int.ofNat 1000115) (Int.ofNat 0) (Int.ofNat 200023) (@Eq.refl ℤ (Int.ofNat 1000115))
                                              have q353 := fun (q301 : Oom.Miss false q65 → False) (q302 : Oom.Miss true q304 → Oom.Miss true q305 → Oom.Miss true q306 → Oom.Miss true q308 → Oom.Miss true q309 → Oom.Miss true (Oom.dot
                                                (Int.ofNat 1000115) Oom.dotU (Oom.dot (Int.negSucc 9999999999999999999999999999999999998996) q64 Oom.dotZ)) → False) (q310 : Oom.Miss true q240) (q311 : Oom.Miss true q241)
                                                (q312 : Oom.Miss true q242) (q313 : Oom.Miss true q284) (q314 : Oom.Miss true q243) (q315 : Oom.Miss true q244) => have q351 := (fun (q317 : Oom.Holds false q65) =>
                                                have q322 := (Oom.fuse_pos _ _ _ _ _ _ q321 rfl rfl rfl true _ q310 q317 :); have q329 := (Oom.fuse_pos _ _ _ _ _ _ q328 rfl rfl rfl true _ q311 q317 :);
                                                have q334 := (Oom.fuse_pos _ _ _ _ _ _ q333 rfl rfl rfl true _ q312 q317 :); have q340 := (Oom.fuse_pos _ _ _ _ _ _ q339 rfl rfl rfl true _ q313 q317 :);
                                                have q345 := (Oom.fuse_pos _ _ _ _ _ _ q344 rfl rfl rfl true _ q314 q317 :); have q350 := (Oom.fuse_pos _ _ _ _ _ _ q349 rfl rfl rfl true _ q315 q317 :);
                                                (q302 q322 q329 q334 q340 q345 q350 :) :); (Oom.pivot _ _ (fun (q316 : Oom.Miss false q65) => q301 q316) q351 :)
                                              let q355 := Oom.L c.R0
                                              let q356 := Oom.dot (Int.ofNat 1000115) Oom.dotU (Oom.dot (Int.ofNat 1) q355 q303)
                                              have q367 := Oom.fuse_both _ _ _ _ _ _ q58 q64 (Int.ofNat 1) (Int.negSucc 9999999999999999999999999999999999998997) (Int.negSucc 9999999999999999999999999999999999998996) rfl
                                              have q368 := Oom.fuse_cancel _ _ _ _ _ _ q367 q355 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q369 := Oom.fuse_both _ _ _ _ _ _ q368 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000115) (Int.ofNat 1000115) (@Eq.refl ℤ (Int.ofNat 1000115))
                                              have q372 := fun (q354 : Oom.Miss true q304 → Oom.Miss true q305 → Oom.Miss true q306 → Oom.Miss true q356 → Oom.Miss true q308 → Oom.Miss true q309 → False) (q357 : Oom.Miss false (Oom.dot
                                                (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q355 (Oom.dot (Int.ofNat 1) q64 Oom.dotZ))) → False) (q358 : Oom.Miss true q304) (q359 : Oom.Miss true q305) (q360 : Oom.Miss true q306)
                                                (q361 : Oom.Miss true q308) (q362 : Oom.Miss true q309) (q363 : Oom.Miss true (Oom.dot (Int.ofNat 1000115) Oom.dotU (Oom.dot
                                                (Int.negSucc 9999999999999999999999999999999999998996) q64 Oom.dotZ))) => have q365 := (fun (q364 : Oom.Miss true q356) => q354 q358 q359 q360 q364 q361 q362 :); have q371 := (fun
                                                (q366 : Oom.Holds true q356) => have q370 := (Oom.fuse_pos _ _ _ _ _ _ q369 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q363 q366 :); (q357 q370 :) :);
                                                (Oom.pivot _ _ q365 q371 :)
                                              let q375 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 9999) q94 (Oom.dot (Int.ofNat 1002) q64 Oom.dotZ))
                                              let q376 := Oom.dot (Int.ofNat 500052) Oom.dotU (Oom.dot (Int.negSucc 4999) q94 (Oom.dot (Int.ofNat 501) q64 Oom.dotZ))
                                              let q377 := Oom.dot (Int.ofNat 1000115) Oom.dotU (Oom.dot (Int.negSucc 9999) q94 (Oom.dot (Int.ofNat 1) q355 (Oom.dot (Int.ofNat 1002) q64 Oom.dotZ)))
                                              let q378 := Oom.dot (Int.ofNat 1000120) Oom.dotU (Oom.dot (Int.negSucc 9998) q94 (Oom.dot (Int.ofNat 1002) q64 q307))
                                              let q379 := Oom.dot (Int.ofNat 333371) Oom.dotU (Oom.dot (Int.negSucc 3332) q94 (Oom.dot (Int.ofNat 334) q64 Oom.dotZ))
                                              have q388 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                                              have q389 := Oom.fuse_both _ _ _ _ _ _ q388 q64 (Int.ofNat 1002) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999998997) rfl
                                              have q390 := Oom.fuse_cancel _ _ _ _ _ _ q389 q94 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                              have q391 := Oom.fuse_both _ _ _ _ _ _ q390 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                              have q393 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000010000) (Int.ofNat 1)
                                              have q394 := Oom.fuse_left _ _ _ _ _ _ q393 q18 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q395 := Oom.fuse_right _ _ _ _ _ _ q394 q64 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 104000000000000009999999999999999999999999999999999999999) rfl
                                              have q396 := Oom.fuse_cancel _ _ _ _ _ _ q395 q94 (Int.negSucc 104000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q397 := Oom.fuse_both _ _ _ _ _ _ q396 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q399 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 5000) (Int.ofNat 1)
                                              have q400 := Oom.fuse_both _ _ _ _ _ _ q399 q64 (Int.ofNat 501) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 4999999999999999999999999999999999999498) rfl
                                              have q401 := Oom.fuse_cancel _ _ _ _ _ _ q400 q94 (Int.negSucc 4999) (Int.ofNat 1) rfl
                                              have q402 := Oom.fuse_both _ _ _ _ _ _ q401 Oom.dotU (Int.ofNat 500052) (Int.ofNat 0) (Int.ofNat 500052) (@Eq.refl ℤ (Int.ofNat 500052))
                                              have q404 := Oom.fuse_left _ _ _ _ _ _ q389 q355 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q405 := Oom.fuse_cancel _ _ _ _ _ _ q404 q94 (Int.negSucc 9999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q406 := Oom.fuse_both _ _ _ _ _ _ q405 Oom.dotU (Int.ofNat 1000115) (Int.ofNat 0) (Int.ofNat 1000115) (@Eq.refl ℤ (Int.ofNat 1000115))
                                              have q408 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999) (Int.ofNat 1)
                                              have q409 := Oom.fuse_left _ _ _ _ _ _ q408 q283 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q410 := Oom.fuse_both _ _ _ _ _ _ q409 q64 (Int.ofNat 1002) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9998999999999999999999999999999999998997) rfl
                                              have q411 := Oom.fuse_cancel _ _ _ _ _ _ q410 q94 (Int.negSucc 9998) (Int.ofNat 1) rfl
                                              have q412 := Oom.fuse_both _ _ _ _ _ _ q411 Oom.dotU (Int.ofNat 1000120) (Int.ofNat 0) (Int.ofNat 1000120) rfl
                                              have q414 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3333) (Int.ofNat 1)
                                              have q415 := Oom.fuse_both _ _ _ _ _ _ q414 q64 (Int.ofNat 334) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 3332999999999999999999999999999999999665) rfl
                                              have q416 := Oom.fuse_cancel _ _ _ _ _ _ q415 q94 (Int.negSucc 3332) (Int.ofNat 1) rfl
                                              have q417 := Oom.fuse_both _ _ _ _ _ _ q416 Oom.dotU (Int.ofNat 333371) (Int.ofNat 0) (Int.ofNat 333371) (@Eq.refl ℤ (Int.ofNat 333371))
                                              have q421 := fun (q373 : Oom.Miss false q95 → False) (q374 : Oom.Miss true q375 → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                                                (Int.negSucc 104000000000000009999) q94 q22)) → Oom.Miss true q376 → Oom.Miss true q377 → Oom.Miss true q378 → Oom.Miss true q379 → False) (q380 : Oom.Miss true q304)
                                                (q381 : Oom.Miss true q305) (q382 : Oom.Miss true q306) (q383 : Oom.Miss true q356) (q384 : Oom.Miss true q308) (q385 : Oom.Miss true q309) => have q419 := (fun (q387 : Oom.Holds false q95) =>
                                                have q392 := (Oom.fuse_pos _ _ _ _ _ _ q391 rfl rfl rfl true _ q380 q387 :); have q398 := (Oom.fuse_pos _ _ _ _ _ _ q397 rfl rfl rfl true _ q381 q387 :);
                                                have q403 := (Oom.fuse_pos _ _ _ _ _ _ q402 rfl rfl rfl true _ q382 q387 :); have q407 := (Oom.fuse_pos _ _ _ _ _ _ q406 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                (@Eq.refl Bool true) true _ q383 q387 :); have q413 := (Oom.fuse_pos _ _ _ _ _ _ q412 rfl rfl rfl true _ q384 q387 :);
                                                have q418 := (Oom.fuse_pos _ _ _ _ _ _ q417 rfl rfl rfl true _ q385 q387 :); (q374 q392 q398 q403 q407 q413 q418 :) :); (Oom.pivot _ _ (fun (q386 : Oom.Miss false q95) => q373 q386) q419 :)
                                              let q424 := Oom.dot (Int.negSucc 103) q147 (Oom.dot (Int.negSucc 9999) q94 q22)
                                              let q425 := Oom.dot (Int.ofNat 0) Oom.dotU q424
                                              have q434 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104) (Int.ofNat 1)
                                              have q435 := Oom.fuse_left _ _ _ _ _ _ q434 q18 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q436 := Oom.fuse_both _ _ _ _ _ _ q435 q94 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000009999) rfl
                                              have q437 := Oom.fuse_cancel _ _ _ _ _ _ q436 q147 (Int.negSucc 103) (Int.ofNat 1) rfl
                                              have q438 := Oom.fuse_both _ _ _ _ _ _ q437 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q442 := fun (q422 : Oom.Miss false q148 → False) (q423 : Oom.Miss true q375 → Oom.Miss true q425 → Oom.Miss true q376 → Oom.Miss true q377 → Oom.Miss true q378 → Oom.Miss true q379 → False)
                                                (q426 : Oom.Miss true q375) (q427 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 104000000000000009999) q94 q22))) (q428 : Oom.Miss true q376)
                                                (q429 : Oom.Miss true q377) (q430 : Oom.Miss true q378) (q431 : Oom.Miss true q379) => have q440 := (fun (q433 : Oom.Holds false q148) =>
                                                have q439 := (Oom.fuse_pos _ _ _ _ _ _ q438 rfl rfl rfl true _ q427 q433 :); (q423 q426 q439 q428 q429 q430 q431 :) :); (Oom.pivot _ _ (fun (q432 : Oom.Miss false q148) => q422 q432) q440 :)
                                              let q444 := Oom.L q9
                                              let q445 := Oom.dot (Int.ofNat 104) q147 (Oom.dot (Int.ofNat 1002) q64 q19)
                                              let q446 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q444 q445)
                                              let q448 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q444 q424)
                                              have q457 := Oom.fuse_right _ _ _ _ _ _ q225 q64 (Int.ofNat 1002) (Int.ofNat 1002) rfl
                                              have q458 := Oom.fuse_left _ _ _ _ _ _ q457 q94 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                              have q459 := Oom.fuse_cancel _ _ _ _ _ _ q458 q147 (Int.negSucc 103) (Int.ofNat 104) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q460 := Oom.fuse_cancel _ _ _ _ _ _ q459 q444 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q461 := Oom.fuse_both _ _ _ _ _ _ q460 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) rfl
                                              have q465 := fun (q443 : Oom.Miss false q446 → False) (q447 : Oom.Miss true q448 → Oom.Miss true q425 → Oom.Miss true q376 → Oom.Miss true q377 → Oom.Miss true q378 → Oom.Miss true q379 → False)
                                                (q449 : Oom.Miss true q375) (q450 : Oom.Miss true q425) (q451 : Oom.Miss true q376) (q452 : Oom.Miss true q377) (q453 : Oom.Miss true q378) (q454 : Oom.Miss true q379) => have q463 := (fun
                                                (q456 : Oom.Holds false q446) => have q462 := (Oom.fuse_pos _ _ _ _ _ _ q461 rfl rfl rfl true _ q449 q456 :); (q447 q462 q450 q451 q452 q453 q454 :) :);
                                                (Oom.pivot _ _ (fun (q455 : Oom.Miss false q446) => q443 q455) q463 :)
                                              have q466 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q9))
                                              let q467 := Oom.L q8
                                              have q468 := Oom.fuse_right _ _ _ _ _ _ q221 q64 (Int.ofNat 1002) (Int.negSucc 1001) rfl
                                              have q469 := Oom.fuse_right _ _ _ _ _ _ q468 q147 (Int.ofNat 104) (Int.negSucc 103) rfl
                                              have q470 := Oom.fuse_left _ _ _ _ _ _ q469 q467 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q471 := Oom.fuse_cancel _ _ _ _ _ _ q470 q444 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q472 := Oom.fuse_both _ _ _ _ _ _ q471 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) rfl
                                              have q473 := Oom.fuse_cancel _ _ _ _ _ _ q225 q64 (Int.negSucc 1001) (Int.ofNat 1002) rfl
                                              have q474 := Oom.fuse_cancel _ _ _ _ _ _ q473 q147 (Int.negSucc 103) (Int.ofNat 104) rfl
                                              have q475 := Oom.fuse_cancel _ _ _ _ _ _ q474 q467 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q476 := Oom.fuse_both _ _ _ _ _ _ q475 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              let q478 := peak fun (i : (Fin q4 × q3.Site) × Fin (spool f)) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * width Bool
                                              let q479 := Oom.L (q14 * q478)
                                              let q480 := Oom.L q478
                                              let q481 := Oom.L q14
                                              let q482 := Oom.dot (Int.ofNat 1) q481 Oom.dotZ
                                              have q485 := fun (q477 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q479 (Oom.dot (Int.ofNat 1) q480 q482)))) (q483 : Oom.Miss false (Oom.dot
                                                (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q479 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q14 q478 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q479 _ _ _
                                                (@Oom.Order.step _ _ q481 q480 _ q482 rfl) rfl) q477) q483
                                              have q486 := Oom.fuse_left _ _ _ _ _ _ q469 q481 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q487 := Oom.fuse_left _ _ _ _ _ _ q486 q480 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q488 := Oom.fuse_cancel _ _ _ _ _ _ q487 q479 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q489 := Oom.fuse_both _ _ _ _ _ _ q488 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                              have q490 := Oom.fuse_left _ _ _ _ _ _ q58 q18 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q491 := Oom.fuse_left _ _ _ _ _ _ q490 q64 (Int.negSucc 1001) (Int.negSucc 1001) rfl
                                              have q492 := Oom.fuse_left _ _ _ _ _ _ q491 q147 (Int.negSucc 103) (Int.negSucc 103) rfl
                                              have q493 := Oom.fuse_left _ _ _ _ _ _ q492 q481 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q494 := Oom.fuse_cancel _ _ _ _ _ _ q493 q480 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q495 := Oom.fuse_both _ _ _ _ _ _ q494 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                              let q497 := Nat.card (Fin q4 × q3.Site)
                                              let q498 := Nat.card (Fin (spool f))
                                              let q499 := q497 * q498
                                              let q500 := Oom.L q499
                                              let q501 := Oom.L q498
                                              let q502 := Oom.L q497
                                              have q505 := fun (q496 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q500 (Oom.dot (Int.ofNat 1) q501 (Oom.dot (Int.ofNat 1) q502 Oom.dotZ))))) (q503 : Oom.Miss false
                                                (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q500 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q499)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q500 _ _ _
                                                (@Oom.Order.step _ _ q502 q501 _ _ rfl) rfl) q496) q503
                                              have q506 := Oom.fuse_left _ _ _ _ _ _ q469 q502 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q507 := Oom.fuse_left _ _ _ _ _ _ q506 q501 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q508 := Oom.fuse_cancel _ _ _ _ _ _ q507 q500 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q509 := Oom.fuse_both _ _ _ _ _ _ q508 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q510 := Oom.fuse_both _ _ _ _ _ _ q225 q64 (Int.negSucc 1001) (Int.ofNat 1000) (Int.negSucc 1) rfl
                                              have q511 := Oom.fuse_cancel _ _ _ _ _ _ q510 q147 (Int.negSucc 103) (Int.ofNat 104) rfl
                                              have q512 := Oom.fuse_left _ _ _ _ _ _ q511 q502 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q513 := Oom.fuse_cancel _ _ _ _ _ _ q512 q501 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q514 := Oom.fuse_both _ _ _ _ _ _ q513 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q515 := Oom.fuse_right _ _ _ _ _ _ q52 q64 (Int.ofNat 2) (Int.negSucc 1) rfl
                                              let q516 := Nat.card (Fin q4)
                                              let q517 := Nat.card q3.Site
                                              let q518 := q516 * q517
                                              let q519 := Oom.L q518
                                              have q520 := Oom.fuse_left _ _ _ _ _ _ q515 q519 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q521 := Oom.fuse_cancel _ _ _ _ _ _ q520 q502 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q522 := Oom.fuse_both _ _ _ _ _ _ q521 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q526 := fun (q523 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q519 (Oom.dot (Int.ofNat 1) (Oom.L q517) (Oom.dot (Int.ofNat 1) (Oom.L q516) Oom.dotZ)))))
                                                (q524 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q519 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q518)) (@Oom.Order.restore _ _ _ _
                                                (@Oom.Order.ins _ q519 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q523) q524
                                              have q527 := Oom.fuse_left _ _ _ _ _ _ q515 (Oom.L q516) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q528 := Oom.fuse_left _ _ _ _ _ _ q527 (Oom.L q517) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q529 := Oom.fuse_cancel _ _ _ _ _ _ q528 q519 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q530 := Oom.fuse_both _ _ _ _ _ _ q529 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q531 := Oom.fuse_both _ _ _ _ _ _ q58 q64 (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q532 := Oom.fuse_left _ _ _ _ _ _ q531 (Oom.L q516) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q533 := Oom.fuse_cancel _ _ _ _ _ _ q532 (Oom.L q517) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q534 := Oom.fuse_both _ _ _ _ _ _ q533 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q535 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q4))
                                              have q536 := Oom.fuse_right _ _ _ _ _ _ q52 q64 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q537 := Oom.fuse_left _ _ _ _ _ _ q536 (Oom.L q4) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q538 := Oom.fuse_cancel _ _ _ _ _ _ q537 (Oom.L q516) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q539 := Oom.fuse_both _ _ _ _ _ _ q538 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q540 := Oom.Laws.L_leRow _ _ (@Base.P_m c.k c.M g.toBase)
                                              have q541 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
                                              have q542 := Oom.fuse_cancel _ _ _ _ _ _ q58 q64 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q543 := Oom.fuse_cancel _ _ _ _ _ _ q542 (Oom.L (2 ^ c.R0) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q544 := Oom.fuse_both _ _ _ _ _ _ q543 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q545 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R0 :))
                                              have q546 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R0)) (Oom.dot (Int.ofNat 1) q64 Oom.dotZ)) :) q545
                                              have q547 := Oom.fuse_pos _ _ _ _ _ _ q544 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q546
                                              have q548 := Oom.fuse_left _ _ _ _ _ _ q536 (Oom.L (2 ^ c.R0) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q549 := Oom.fuse_cancel _ _ _ _ _ _ q548 (Oom.L c.r0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q550 := Oom.fuse_both _ _ _ _ _ _ q549 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q551 := Oom.fuse_neg _ _ _ _ _ _ q550 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q547
                                              let q552 := Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R0)) Oom.dotZ
                                              have q553 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.r0) q552))) _ q541 q551
                                              have q554 := Oom.fuse_cancel _ _ _ _ _ _ q542 (Oom.L c.r0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q555 := Oom.fuse_both _ _ _ _ _ _ q554 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q556 := Oom.fuse_pos _ _ _ _ _ _ q555 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q553)
                                              have q557 := Oom.fuse_left _ _ _ _ _ _ q536 (Oom.L c.r0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              let q558 := g.P
                                              have q559 := Oom.fuse_cancel _ _ _ _ _ _ q557 (Oom.L q558) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q560 := Oom.fuse_both _ _ _ _ _ _ q559 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q561 := Oom.fuse_neg _ _ _ _ _ _ q560 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q556
                                              have q562 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q558) (Oom.dot (Int.ofNat 1) (Oom.L c.r0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                (@P_upper c g)) q561
                                              have q563 := Oom.fuse_cancel _ _ _ _ _ _ q542 (Oom.L q558) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q564 := Oom.fuse_both _ _ _ _ _ _ q563 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q565 := Oom.fuse_pos _ _ _ _ _ _ q564 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q562)
                                              have q566 := Oom.fuse_left _ _ _ _ _ _ q536 (Oom.L q558) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q567 := Oom.fuse_cancel _ _ _ _ _ _ q566 (Oom.L q4) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q568 := Oom.fuse_both _ _ _ _ _ _ q567 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q569 := Oom.fuse_neg _ _ _ _ _ _ q568 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q565
                                              have q570 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q4) (Oom.dot (Int.ofNat 1) (Oom.L q558) Oom.dotZ)))) _ q540 q569
                                              have q571 := Oom.fuse_cancel _ _ _ _ _ _ q542 (Oom.L q4) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q572 := Oom.fuse_both _ _ _ _ _ _ q571 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q573 := Oom.fuse_pos _ _ _ _ _ _ q572 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q570)
                                              have q574 := Oom.fuse_neg _ _ _ _ _ _ q539 rfl rfl rfl false false q573
                                              have q575 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q516) (Oom.dot (Int.ofNat 1) (Oom.L q4) Oom.dotZ)))) _ q535 q574
                                              have q576 := Oom.fuse_cancel _ _ _ _ _ _ q542 (Oom.L q516) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q577 := Oom.fuse_both _ _ _ _ _ _ q576 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q578 := Oom.fuse_pos _ _ _ _ _ _ q577 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q575)
                                              have q579 := Oom.Laws.L_leRow _ _ (@Base.P_site c.k c.M g.toBase)
                                              have q580 := Oom.fuse_cancel _ _ _ _ _ _ q566 (Oom.L q517) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q581 := Oom.fuse_both _ _ _ _ _ _ q580 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q582 := Oom.fuse_neg _ _ _ _ _ _ q581 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q565
                                              have q583 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q517) (Oom.dot (Int.ofNat 1) (Oom.L q558) Oom.dotZ)))) _ q579 q582
                                              have q584 := Oom.fuse_pos _ _ _ _ _ _ q534 rfl rfl rfl true _ q578 (Oom.FM.Forward.toHolds _ _ q583)
                                              have q585 := Oom.fuse_neg _ _ _ _ _ _ q530 rfl rfl rfl false false q584
                                              have q586 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
                                              have q587 := Oom.fuse_right _ _ _ _ _ _ q586 q34 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999) rfl
                                              have q588 := Oom.fuse_cancel _ _ _ _ _ _ q587 q64 (Int.negSucc 1) (Int.ofNat 1) rfl
                                              have q589 := Oom.fuse_both _ _ _ _ _ _ q588 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q590 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q51 q62)
                                              have q591 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000) (Int.ofNat 2000000000000000000000000000000000001)
                                              have q592 := Oom.fuse_cancel _ _ _ _ _ _ q591 q34 (Int.negSucc 1999999999999999999) (Int.ofNat 1) rfl
                                              have q593 := Oom.fuse_both _ _ _ _ _ _ q592 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                              have q594 := Oom.fuse_pos _ _ _ _ _ _ q593 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q590
                                              have q595 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q82 q92)
                                              have q596 := Oom.fuse_pos _ _ _ _ _ _ q589 rfl rfl rfl true _ q594 q595
                                              have q597 := Oom.fuse_cancel _ _ _ _ _ _ q515 q519 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q598 := Oom.fuse_both _ _ _ _ _ _ q597 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                              have q599 := Oom.fuse_neg _ _ _ _ _ _ q598 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q596
                                              have q600 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q526 q585 q599)
                                              have q601 := Oom.fuse_cancel _ _ _ _ _ _ q58 q64 (Int.negSucc 1) (Int.ofNat 2) rfl
                                              have q602 := Oom.fuse_cancel _ _ _ _ _ _ q601 q519 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q603 := Oom.fuse_both _ _ _ _ _ _ q602 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q604 := Oom.fuse_pos _ _ _ _ _ _ q603 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q600
                                              have q605 := Oom.fuse_neg _ _ _ _ _ _ q522 rfl rfl rfl false false q604
                                              have q606 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q502 (Oom.dot (Int.ofNat 1) q519 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q497 _
                                                (@Oom.eq_le q497 _ (@Nat.card_prod _ _))) q605
                                              have q607 := Oom.fuse_cancel _ _ _ _ _ _ q601 q502 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q608 := Oom.fuse_both _ _ _ _ _ _ q607 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q609 := Oom.fuse_pos _ _ _ _ _ _ q608 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q606)
                                              have q610 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin (spool f)))
                                              have q611 := Oom.fuse_right _ _ _ _ _ _ q221 q64 (Int.ofNat 1000) (Int.negSucc 999) rfl
                                              have q612 := Oom.fuse_right _ _ _ _ _ _ q611 q147 (Int.ofNat 104) (Int.negSucc 103) rfl
                                              have q613 := Oom.fuse_left _ _ _ _ _ _ q612 (Oom.L (spool f)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q614 := Oom.fuse_cancel _ _ _ _ _ _ q613 q501 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q615 := Oom.fuse_both _ _ _ _ _ _ q614 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q616 := Oom.fuse_cancel _ _ _ _ _ _ q225 q64 (Int.negSucc 999) (Int.ofNat 1000) rfl
                                              have q617 := Oom.fuse_cancel _ _ _ _ _ _ q616 q147 (Int.negSucc 103) (Int.ofNat 104) rfl
                                              have q618 := Oom.fuse_cancel _ _ _ _ _ _ q617 (Oom.L (spool f)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q619 := Oom.fuse_both _ _ _ _ _ _ q618 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              let q621 := c.r0 ^ shield 1000
                                              let q622 := f.w * q621
                                              let q623 := Oom.L q622
                                              let q624 := Oom.L q621
                                              let q625 := Oom.L f.w
                                              have q628 := fun (q620 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q623 (Oom.dot (Int.ofNat 1) q624 (Oom.dot (Int.ofNat 1) q625 Oom.dotZ))))) (q626 : Oom.Miss false
                                                (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q623 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q622)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q623 _ _ _
                                                (@Oom.Order.step _ _ q625 q624 _ _ rfl) rfl) q620) q626
                                              have q629 := Oom.fuse_left _ _ _ _ _ _ q612 q625 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q630 := Oom.fuse_left _ _ _ _ _ _ q629 q624 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q631 := Oom.fuse_cancel _ _ _ _ _ _ q630 q623 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q632 := Oom.fuse_both _ _ _ _ _ _ q631 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q633 := Oom.fuse_cancel _ _ _ _ _ _ q490 q64 (Int.negSucc 999) (Int.ofNat 1000) rfl
                                              have q634 := Oom.fuse_left _ _ _ _ _ _ q633 q147 (Int.negSucc 103) (Int.negSucc 103) rfl
                                              have q635 := Oom.fuse_left _ _ _ _ _ _ q634 q625 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q636 := Oom.fuse_cancel _ _ _ _ _ _ q635 q624 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q637 := Oom.fuse_both _ _ _ _ _ _ q636 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q638 := Oom.fuse_right _ _ _ _ _ _ q221 q147 (Int.ofNat 104) (Int.negSucc 103) rfl
                                              let q639 := c.s ^ shield 104
                                              let q640 := f.d * q639
                                              let q641 := Oom.L q640
                                              have q642 := Oom.fuse_left _ _ _ _ _ _ q638 q641 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q643 := Oom.fuse_cancel _ _ _ _ _ _ q642 q625 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q644 := Oom.fuse_both _ _ _ _ _ _ q643 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              let q646 := Oom.L q639
                                              let q648 := Oom.dot (Int.negSucc 0) q641 Oom.dotZ
                                              have q650 := fun (q645 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q641 (Oom.dot (Int.ofNat 1) q646 (Oom.dot (Int.ofNat 1) q204 Oom.dotZ))))) (q647 : Oom.Miss false
                                                (Oom.dot (Int.negSucc 0) Oom.dotU q648)) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q640)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q641 _ _ _
                                                (@Oom.Order.step _ _ q204 q646 _ _ rfl) rfl) q645) q647
                                              have q651 := Oom.fuse_left _ _ _ _ _ _ q638 q204 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q652 := Oom.fuse_left _ _ _ _ _ _ q651 q646 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q653 := Oom.fuse_cancel _ _ _ _ _ _ q652 q641 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q654 := Oom.fuse_both _ _ _ _ _ _ q653 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q655 := Oom.fuse_cancel _ _ _ _ _ _ q490 q147 (Int.negSucc 103) (Int.ofNat 104) rfl
                                              have q656 := Oom.fuse_left _ _ _ _ _ _ q655 q204 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q657 := Oom.fuse_cancel _ _ _ _ _ _ q656 q646 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q658 := Oom.fuse_both _ _ _ _ _ _ q657 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q659 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q639) _ (shield_eq 104) (@Eq.refl Bool true)
                                              have q660 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 104)
                                              have q661 := Oom.fuse_right _ _ _ _ _ _ q660 q147 (Int.ofNat 104) (Int.negSucc 0) rfl
                                              have q662 := Oom.fuse_left _ _ _ _ _ _ q661 q175 (Int.ofNat 104) (Int.ofNat 1) rfl
                                              have q663 := Oom.fuse_cancel _ _ _ _ _ _ q662 q646 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q664 := Oom.fuse_both _ _ _ _ _ _ q663 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q665 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                                              have q666 := Oom.fuse_right _ _ _ _ _ _ q52 q147 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q667 := Oom.fuse_left _ _ _ _ _ _ q666 q189 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q668 := Oom.fuse_cancel _ _ _ _ _ _ q667 q175 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q669 := Oom.fuse_both _ _ _ _ _ _ q668 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q670 := Oom.fuse_cancel _ _ _ _ _ _ q58 q147 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q671 := Oom.fuse_cancel _ _ _ _ _ _ q670 q189 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q672 := Oom.fuse_both _ _ _ _ _ _ q671 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q673 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
                                              have q674 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q189 (Oom.dot (Int.ofNat 1) q147 Oom.dotZ))) q673
                                              have q675 := Oom.fuse_pos _ _ _ _ _ _ q672 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q674
                                              have q676 := Oom.fuse_neg _ _ _ _ _ _ q669 rfl rfl rfl false false q675
                                              have q677 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q175 (Oom.dot (Int.ofNat 1) q189 Oom.dotZ)))) _ q665 q676
                                              have q678 := Oom.fuse_cancel _ _ _ _ _ _ q670 q175 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q679 := Oom.fuse_both _ _ _ _ _ _ q678 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q680 := Oom.fuse_pos _ _ _ _ _ _ q679 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q677)
                                              have q681 := Oom.fuse_neg _ _ _ _ _ _ q664 rfl rfl rfl false false q680
                                              have q682 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000) (Int.ofNat 1)
                                              have q683 := Oom.fuse_right _ _ _ _ _ _ q682 q64 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
                                              have q684 := Oom.fuse_cancel _ _ _ _ _ _ q683 q94 (Int.negSucc 103999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q685 := Oom.fuse_both _ _ _ _ _ _ q684 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q686 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                              have q687 := @Eq.refl ℤ (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999)
                                              have q688 := Oom.fuse_right _ _ _ _ _ _ q686 q34 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) q687
                                              have q689 := Oom.fuse_cancel _ _ _ _ _ _ q688 q64 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q690 := Oom.fuse_both _ _ _ _ _ _ q689 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q691 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000)
                                                (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                              have q692 := Oom.fuse_cancel _ _ _ _ _ _ q691 q34 (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q693 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                              have q694 := Oom.fuse_both _ _ _ _ _ _ q692 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q693
                                              have q695 := Oom.fuse_pos _ _ _ _ _ _ q694 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q590
                                              have q696 := Oom.fuse_pos _ _ _ _ _ _ q690 rfl rfl rfl true _ q695 q595
                                              have q697 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q112 q145)
                                              have q698 := Oom.fuse_pos _ _ _ _ _ _ q685 rfl rfl rfl true _ q696 q697
                                              have q699 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q163 q173)
                                              have q700 := Oom.fuse_right _ _ _ _ _ _ q434 q94 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999) rfl
                                              have q701 := Oom.fuse_cancel _ _ _ _ _ _ q700 q147 (Int.negSucc 103) (Int.ofNat 1) rfl
                                              have q702 := Oom.fuse_both _ _ _ _ _ _ q701 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q703 := Oom.fuse_pos _ _ _ _ _ _ q702 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q698 q699
                                              have q704 := Oom.fuse_right _ _ _ _ _ _ q52 q147 (Int.ofNat 104) (Int.negSucc 103) rfl
                                              have q705 := Oom.fuse_cancel _ _ _ _ _ _ q704 q646 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q706 := Oom.fuse_both _ _ _ _ _ _ q705 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                              have q707 := Oom.fuse_neg _ _ _ _ _ _ q706 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q703
                                              let q708 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q646 Oom.dotZ)
                                              have q709 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q646 (Oom.dot (Int.ofNat 104) q175 Oom.dotZ)))) (Oom.Miss false q708) _ q659 q681 q707
                                              have q710 := Oom.fuse_pos _ _ _ _ _ _ q658 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ q22 q19 _ q225 q204 _ _ (@Eq.refl ℤ
                                                (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ q232))
                                                (Oom.FM.Forward.toHolds _ _ q709)
                                              have q711 := Oom.fuse_neg _ _ _ _ _ _ q654 rfl rfl rfl false false q710
                                              have q712 := Oom.fuse_left _ _ _ _ _ _ q682 q18 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q713 := Oom.fuse_right _ _ _ _ _ _ q712 q64 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
                                              have q714 := Oom.fuse_cancel _ _ _ _ _ _ q713 q94 (Int.negSucc 103999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q715 := Oom.fuse_both _ _ _ _ _ _ q714 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q716 := Oom.fuse_left _ _ _ _ _ _ q686 q18 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q717 := Oom.fuse_right _ _ _ _ _ _ q716 q34 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) q687
                                              have q718 := Oom.fuse_cancel _ _ _ _ _ _ q717 q64 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q719 := Oom.fuse_both _ _ _ _ _ _ q718 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q720 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                              have q721 := Oom.fuse_left _ _ _ _ _ _ q720 q18 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q722 := Oom.fuse_cancel _ _ _ _ _ _ q721 q34 (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q723 := Oom.fuse_both _ _ _ _ _ _ q722 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999)
                                                (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q693
                                              have q724 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                              have q725 := Oom.fuse_cancel _ _ _ _ _ _ q724 q18 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q726 := Oom.fuse_both _ _ _ _ _ _ q725 Oom.dotU (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 0)
                                                (Int.negSucc 0) q693
                                              have q727 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor f.bits)
                                              have q728 := Oom.fuse_pos _ _ _ _ _ _ q726 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q727
                                              have q729 := Oom.fuse_pos _ _ _ _ _ _ q723 rfl rfl rfl true _ q728 q590
                                              have q730 := Oom.fuse_pos _ _ _ _ _ _ q719 rfl rfl rfl true _ q729 q595
                                              have q731 := Oom.fuse_pos _ _ _ _ _ _ q715 rfl rfl rfl true _ q730 q697
                                              have q732 := Oom.fuse_right _ _ _ _ _ _ q435 q94 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999) rfl
                                              have q733 := Oom.fuse_cancel _ _ _ _ _ _ q732 q147 (Int.negSucc 103) (Int.ofNat 1) rfl
                                              have q734 := Oom.fuse_both _ _ _ _ _ _ q733 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q735 := Oom.fuse_pos _ _ _ _ _ _ q734 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q731 q699
                                              have q736 := Oom.fuse_cancel _ _ _ _ _ _ q638 q641 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q737 := Oom.fuse_both _ _ _ _ _ _ q736 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q738 := Oom.fuse_neg _ _ _ _ _ _ q737 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q735
                                              have q739 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q650 q711 q738)
                                              have q740 := Oom.fuse_cancel _ _ _ _ _ _ q225 q147 (Int.negSucc 103) (Int.ofNat 104) rfl
                                              have q741 := Oom.fuse_cancel _ _ _ _ _ _ q740 q641 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q742 := Oom.fuse_both _ _ _ _ _ _ q741 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q743 := Oom.fuse_pos _ _ _ _ _ _ q742 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q739
                                              have q744 := Oom.fuse_neg _ _ _ _ _ _ q644 rfl rfl rfl false false q743
                                              have q745 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q625 (Oom.dot (Int.ofNat 1) q641 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                                                (@Focus.w_eq c f))) q744
                                              have q746 := Oom.fuse_cancel _ _ _ _ _ _ q740 q625 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q747 := Oom.fuse_both _ _ _ _ _ _ q746 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q748 := Oom.fuse_pos _ _ _ _ _ _ q747 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q745)
                                              have q749 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q621) _ (shield_eq 1000) (@Eq.refl Bool true)
                                              have q750 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000)
                                              have q751 := Oom.fuse_right _ _ _ _ _ _ q750 q64 (Int.ofNat 1000) (Int.negSucc 0) rfl
                                              have q752 := Oom.fuse_left _ _ _ _ _ _ q751 (Oom.L c.r0) (Int.ofNat 1000) (Int.ofNat 1) rfl
                                              have q753 := Oom.fuse_cancel _ _ _ _ _ _ q752 q624 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q754 := Oom.fuse_both _ _ _ _ _ _ q753 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q755 := Oom.fuse_neg _ _ _ _ _ _ q754 rfl rfl rfl false false q556
                                              have q756 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000) (Int.ofNat 1)
                                              have q757 := Oom.fuse_right _ _ _ _ _ _ q756 q34 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999) rfl
                                              have q758 := Oom.fuse_cancel _ _ _ _ _ _ q757 q64 (Int.negSucc 999) (Int.ofNat 1) rfl
                                              have q759 := Oom.fuse_both _ _ _ _ _ _ q758 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q760 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000) (Int.ofNat 1000000000000000000000000000000000000001)
                                              have q761 := Oom.fuse_cancel _ _ _ _ _ _ q760 q34 (Int.negSucc 999999999999999999999) (Int.ofNat 1) rfl
                                              have q762 := Oom.fuse_both _ _ _ _ _ _ q761 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                              have q763 := Oom.fuse_pos _ _ _ _ _ _ q762 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q590
                                              have q764 := Oom.fuse_pos _ _ _ _ _ _ q759 rfl rfl rfl true _ q763 q595
                                              have q765 := Oom.fuse_right _ _ _ _ _ _ q52 q64 (Int.ofNat 1000) (Int.negSucc 999) rfl
                                              have q766 := Oom.fuse_cancel _ _ _ _ _ _ q765 q624 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q767 := Oom.fuse_both _ _ _ _ _ _ q766 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                              have q768 := Oom.fuse_neg _ _ _ _ _ _ q767 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q764
                                              have q769 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q624 (Oom.dot (Int.ofNat 1000) (Oom.L c.r0) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q624 Oom.dotZ))) _ q749 q755 q768
                                              have q770 := Oom.fuse_pos _ _ _ _ _ _ q637 rfl rfl rfl true _ q748 (Oom.FM.Forward.toHolds _ _ q769)
                                              have q771 := Oom.fuse_neg _ _ _ _ _ _ q632 rfl rfl rfl false false q770
                                              have q772 := Oom.fuse_left _ _ _ _ _ _ q435 q64 (Int.negSucc 999) (Int.negSucc 999) rfl
                                              have q773 := Oom.fuse_right _ _ _ _ _ _ q772 q94 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999) rfl
                                              have q774 := Oom.fuse_cancel _ _ _ _ _ _ q773 q147 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q775 := Oom.fuse_both _ _ _ _ _ _ q774 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q776 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001000) (Int.ofNat 1)
                                              have q777 := Oom.fuse_left _ _ _ _ _ _ q776 q18 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q778 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000999999999999999999999)
                                              have q779 := Oom.fuse_right _ _ _ _ _ _ q777 q34 (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000000999999999999999999999) q778
                                              have q780 := Oom.fuse_cancel _ _ _ _ _ _ q779 q64 (Int.negSucc 104000000000000000000000000000000000000000000000000000999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q781 := Oom.fuse_both _ _ _ _ _ _ q780 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                              have q782 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001000000000000000000000) (Int.ofNat 1)
                                              have q783 := Oom.fuse_left _ _ _ _ _ _ q782 q18 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q784 := Oom.fuse_cancel _ _ _ _ _ _ q783 q34 (Int.negSucc 104000000000000000000000000000000000000000000000000000999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q785 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000)
                                              have q786 := Oom.fuse_both _ _ _ _ _ _ q784 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999)
                                                (Int.negSucc 104000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000) q785
                                              have q787 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001000000000000000000000000000000000000001)
                                              have q788 := Oom.fuse_cancel _ _ _ _ _ _ q787 q18 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q789 := Oom.fuse_both _ _ _ _ _ _ q788 Oom.dotU (Int.negSucc 104000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000) (Int.ofNat 0)
                                                (Int.negSucc 0) q785
                                              have q790 := Oom.fuse_pos _ _ _ _ _ _ q789 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q727
                                              have q791 := Oom.fuse_pos _ _ _ _ _ _ q786 rfl rfl rfl true _ q790 q590
                                              have q792 := Oom.fuse_pos _ _ _ _ _ _ q781 rfl rfl rfl true _ q791 q595
                                              have q793 := Oom.fuse_both _ _ _ _ _ _ q712 q64 (Int.negSucc 999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000000999) rfl
                                              have q794 := Oom.fuse_cancel _ _ _ _ _ _ q793 q94 (Int.negSucc 103999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q795 := Oom.fuse_both _ _ _ _ _ _ q794 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q796 := Oom.fuse_pos _ _ _ _ _ _ q795 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q792 q697
                                              have q797 := Oom.fuse_pos _ _ _ _ _ _ q775 rfl rfl rfl true _ q796 q699
                                              have q798 := Oom.fuse_cancel _ _ _ _ _ _ q612 q623 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q799 := Oom.fuse_both _ _ _ _ _ _ q798 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q800 := Oom.fuse_neg _ _ _ _ _ _ q799 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q797
                                              have q801 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q628 q771 q800)
                                              have q802 := Oom.fuse_cancel _ _ _ _ _ _ q617 q623 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q803 := Oom.fuse_both _ _ _ _ _ _ q802 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q804 := Oom.fuse_pos _ _ _ _ _ _ q803 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q801
                                              have q805 := Oom.fuse_left _ _ _ _ _ _ q612 q623 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q806 := Oom.fuse_cancel _ _ _ _ _ _ q805 (Oom.L (spool f)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q807 := Oom.fuse_both _ _ _ _ _ _ q806 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q808 := Oom.fuse_neg _ _ _ _ _ _ q807 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q804
                                              have q809 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (spool f)) (Oom.dot (Int.ofNat 1) q623 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                (@Oom.eq_le _ _ rfl)) q808
                                              have q810 := Oom.fuse_pos _ _ _ _ _ _ q619 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q809)
                                              have q811 := Oom.fuse_neg _ _ _ _ _ _ q615 rfl rfl rfl false false q810
                                              have q812 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q501 (Oom.dot (Int.ofNat 1) (Oom.L (spool f)) Oom.dotZ)))) _ q610 q811
                                              have q813 := Oom.fuse_pos _ _ _ _ _ _ q514 rfl rfl rfl true _ q609 (Oom.FM.Forward.toHolds _ _ q812)
                                              have q814 := Oom.fuse_neg _ _ _ _ _ _ q509 rfl rfl rfl false false q813
                                              have q815 := Oom.fuse_left _ _ _ _ _ _ q435 q64 (Int.negSucc 1001) (Int.negSucc 1001) rfl
                                              have q816 := Oom.fuse_right _ _ _ _ _ _ q815 q94 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999) rfl
                                              have q817 := Oom.fuse_cancel _ _ _ _ _ _ q816 q147 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q818 := Oom.fuse_both _ _ _ _ _ _ q817 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q819 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001002) (Int.ofNat 1)
                                              have q820 := Oom.fuse_left _ _ _ _ _ _ q819 q18 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q821 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000001001999999999999999999)
                                              have q822 := Oom.fuse_right _ _ _ _ _ _ q820 q34 (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000001001999999999999999999) q821
                                              have q823 := Oom.fuse_cancel _ _ _ _ _ _ q822 q64 (Int.negSucc 104000000000000000000000000000000000000000000000000001001) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q824 := Oom.fuse_both _ _ _ _ _ _ q823 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                              have q825 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001002000000000000000000) (Int.ofNat 1)
                                              have q826 := Oom.fuse_left _ _ _ _ _ _ q825 q18 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q827 := Oom.fuse_cancel _ _ _ _ _ _ q826 q34 (Int.negSucc 104000000000000000000000000000000000000000000000000001001999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q828 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000)
                                              have q829 := Oom.fuse_both _ _ _ _ _ _ q827 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999)
                                                (Int.negSucc 104000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000) q828
                                              have q830 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001002000000000000000000000000000000000001)
                                              have q831 := Oom.fuse_cancel _ _ _ _ _ _ q830 q18 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q832 := Oom.fuse_both _ _ _ _ _ _ q831 Oom.dotU (Int.negSucc 104000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000) (Int.ofNat 0)
                                                (Int.negSucc 0) q828
                                              have q833 := Oom.fuse_pos _ _ _ _ _ _ q832 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q727
                                              have q834 := Oom.fuse_pos _ _ _ _ _ _ q829 rfl rfl rfl true _ q833 q590
                                              have q835 := Oom.fuse_pos _ _ _ _ _ _ q824 rfl rfl rfl true _ q834 q595
                                              have q836 := Oom.fuse_both _ _ _ _ _ _ q712 q64 (Int.negSucc 1001) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000001001) rfl
                                              have q837 := Oom.fuse_cancel _ _ _ _ _ _ q836 q94 (Int.negSucc 103999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q838 := Oom.fuse_both _ _ _ _ _ _ q837 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q839 := Oom.fuse_pos _ _ _ _ _ _ q838 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q835 q697
                                              have q840 := Oom.fuse_pos _ _ _ _ _ _ q818 rfl rfl rfl true _ q839 q699
                                              have q841 := Oom.fuse_cancel _ _ _ _ _ _ q469 q500 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q842 := Oom.fuse_both _ _ _ _ _ _ q841 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q843 := Oom.fuse_neg _ _ _ _ _ _ q842 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q840
                                              have q844 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q505 q814 q843)
                                              have q845 := Oom.fuse_cancel _ _ _ _ _ _ q474 q500 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q846 := Oom.fuse_both _ _ _ _ _ _ q845 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q847 := Oom.fuse_pos _ _ _ _ _ _ q846 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q844
                                              have q848 := Oom.fuse_left _ _ _ _ _ _ q469 q500 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q849 := Oom.fuse_cancel _ _ _ _ _ _ q848 q481 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q850 := Oom.fuse_both _ _ _ _ _ _ q849 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q851 := Oom.fuse_neg _ _ _ _ _ _ q850 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q847
                                              have q852 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q481 (Oom.dot (Int.ofNat 1) q500 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q14 _
                                                (@Oom.eq_le q14 _ (@Nat.card_prod _ _))) q851
                                              have q853 := Oom.fuse_cancel _ _ _ _ _ _ q474 q481 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q854 := Oom.fuse_both _ _ _ _ _ _ q853 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q855 := Oom.fuse_pos _ _ _ _ _ _ q854 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q852)
                                              have q857 := fun (q856 : (Fin q4 × q3.Site) × Fin (spool f)) => Nat.le_refl (0 + (0 + 0) + 4 * width Bool)
                                              have q858 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + (0 + 0) + 4 * width Bool))
                                              have q861 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (4 * width Bool))
                                              have q863 := fun (q859 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (4 * width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1)
                                                (Oom.L 4) Oom.dotZ))))) (q860 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (4 * width Bool)) Oom.dotZ))) => And.left q861 (@Oom.Order.restore _ _ _ _
                                                (@Oom.Order.ins _ _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q859) q860
                                              have q864 := Oom.fuse_left _ _ _ _ _ _ q52 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q865 := Oom.fuse_left _ _ _ _ _ _ q864 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q866 := Oom.fuse_cancel _ _ _ _ _ _ q865 (Oom.L (4 * width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q867 := Oom.fuse_both _ _ _ _ _ _ q866 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                              have q868 := Oom.fuse_left _ _ _ _ _ _ q52 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q869 := Oom.fuse_cancel _ _ _ _ _ _ q868 (Oom.L (width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q870 := Oom.fuse_both _ _ _ _ _ _ q869 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q871 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q872 := Oom.fuse_both _ _ _ _ _ _ q871 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q873 := Oom.fuse_pos _ _ _ _ _ _ q872 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                                              have q874 := Oom.fuse_neg _ _ _ _ _ _ q870 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q873
                                              have q875 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _
                                                (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ width_bool)) q874
                                              have q876 := Oom.fuse_left _ _ _ _ _ _ q58 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q877 := Oom.fuse_cancel _ _ _ _ _ _ q876 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q878 := Oom.fuse_both _ _ _ _ _ _ q877 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                                              have q879 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.L 4) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q880 := Oom.fuse_both _ _ _ _ _ _ q879 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                              have q881 := Oom.fuse_pos _ _ _ _ _ _ q880 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 4 rfl 2 (@Eq.refl Bool true)))
                                              have q882 := Oom.fuse_pos _ _ _ _ _ _ q878 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q881 (Oom.FM.Forward.toHolds _ _ q875)
                                              have q883 := Oom.fuse_neg _ _ _ _ _ _ q867 rfl rfl rfl false false q882
                                              have q884 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 3)
                                              have q885 := Oom.fuse_cancel _ _ _ _ _ _ q884 (Oom.L (4 * width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q886 := Oom.fuse_both _ _ _ _ _ _ q885 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 0) rfl
                                              have q887 := Oom.fuse_neg _ _ _ _ _ _ q886 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false (Oom.miss_neg true (Int.negSucc 0) rfl)
                                              have q888 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q863 q883 q887)
                                              have q889 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.L (4 * width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q890 := Oom.fuse_both _ _ _ _ _ _ q889 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                                              have q891 := Oom.fuse_pos _ _ _ _ _ _ q890 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q888
                                              have q892 := Oom.fuse_left _ _ _ _ _ _ q52 (Oom.L (4 * width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q893 := Oom.fuse_cancel _ _ _ _ _ _ q892 (Oom.L (0 + (0 + 0) + 4 * width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q894 := Oom.fuse_both _ _ _ _ _ _ q893 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                              have q895 := Oom.fuse_neg _ _ _ _ _ _ q894 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q891
                                              have q896 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + (0 + 0)))
                                              have q897 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                                              have q898 := Oom.fuse_left _ _ _ _ _ _ q52 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q899 := Oom.fuse_cancel _ _ _ _ _ _ q898 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q900 := Oom.fuse_both _ _ _ _ _ _ q899 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q901 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q902 := Oom.fuse_both _ _ _ _ _ _ q901 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                              have q903 := Oom.fuse_pos _ _ _ _ _ _ q902 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                              have q904 := Oom.fuse_neg _ _ _ _ _ _ q900 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q903
                                              have q905 := Oom.fuse_both _ _ _ _ _ _ q901 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q906 := Oom.fuse_pos _ _ _ _ _ _ q905 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                                              have q907 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q906
                                              have q908 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _
                                                (And.right q897) q904 q907
                                              have q909 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q910 := Oom.fuse_both _ _ _ _ _ _ q909 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                              have q911 := Oom.fuse_pos _ _ _ _ _ _ q910 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q908)
                                              have q912 := Oom.fuse_left _ _ _ _ _ _ q52 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q913 := Oom.fuse_cancel _ _ _ _ _ _ q912 (Oom.L (0 + (0 + 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q914 := Oom.fuse_both _ _ _ _ _ _ q913 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q915 := Oom.fuse_neg _ _ _ _ _ _ q914 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q911
                                              have q916 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + (0 + 0))) (Oom.dot (Int.ofNat 1) (Oom.L (0 + 0)) Oom.dotZ)))) _ _
                                                (And.right (And.right q896)) q915 (@Oom.FM.Forward.constImp _ _ q906)
                                              have q917 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.L (0 + (0 + 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q918 := Oom.fuse_both _ _ _ _ _ _ q917 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q919 := Oom.fuse_pos _ _ _ _ _ _ q918 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q916)
                                              have q920 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + (0 + 0) + 4 * width Bool)) Oom.dotZ))) _ q919
                                              have q921 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + (0 + 0) + 4 * width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L
                                                (4 * width Bool)) Oom.dotZ)))) _ _ (And.right (And.right q858)) q895 q920
                                              have q922 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.L (0 + (0 + 0) + 4 * width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q923 := Oom.fuse_both _ _ _ _ _ _ q922 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q924 := Oom.fuse_pos _ _ _ _ _ _ q923 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q921)
                                              have q925 := Oom.fuse_left _ _ _ _ _ _ q52 (Oom.L (0 + (0 + 0) + 4 * width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q926 := Oom.fuse_cancel _ _ _ _ _ _ q925 q480 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q927 := Oom.fuse_both _ _ _ _ _ _ q926 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                              have q928 := Oom.fuse_neg _ _ _ _ _ _ q927 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q924
                                              have q929 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q480 (Oom.dot (Int.ofNat 1) (Oom.L (0 + (0 + 0) + 4 * width Bool)) Oom.dotZ)))) _
                                                (Oom.Laws.L_leRow _ _ (peak_le q857)) q928
                                              have q930 := Oom.fuse_pos _ _ _ _ _ _ q495 rfl rfl rfl true _ q855 (Oom.FM.Forward.toHolds _ _ q929)
                                              have q931 := Oom.fuse_neg _ _ _ _ _ _ q489 rfl rfl rfl false false q930
                                              have q932 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001002000000000000000000000000000000000003)
                                              have q933 := Oom.fuse_cancel _ _ _ _ _ _ q932 q18 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q934 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000001002000000000000000000000000000000000002)
                                              have q935 := Oom.fuse_both _ _ _ _ _ _ q933 Oom.dotU (Int.negSucc 104000000000000000000000000000000000000000000000000001002000000000000000000000000000000000002) (Int.ofNat 0)
                                                (Int.negSucc 0) q934
                                              have q936 := Oom.fuse_pos _ _ _ _ _ _ q935 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q727
                                              have q937 := Oom.fuse_both _ _ _ _ _ _ q827 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999)
                                                (Int.negSucc 104000000000000000000000000000000000000000000000000001002000000000000000000000000000000000002) rfl
                                              have q938 := Oom.fuse_pos _ _ _ _ _ _ q937 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q936 q590
                                              have q939 := Oom.fuse_both _ _ _ _ _ _ q823 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
                                              have q940 := Oom.fuse_pos _ _ _ _ _ _ q939 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q938 q595
                                              have q941 := Oom.fuse_both _ _ _ _ _ _ q837 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
                                              have q942 := Oom.fuse_pos _ _ _ _ _ _ q941 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q940 q697
                                              have q943 := Oom.fuse_both _ _ _ _ _ _ q817 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) rfl
                                              have q944 := Oom.fuse_pos _ _ _ _ _ _ q943 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q942 q699
                                              have q945 := Oom.fuse_cancel _ _ _ _ _ _ q469 q479 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q946 := Oom.fuse_both _ _ _ _ _ _ q945 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                                              have q947 := Oom.fuse_neg _ _ _ _ _ _ q946 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q944
                                              have q948 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q485 q931 q947)
                                              have q949 := Oom.fuse_cancel _ _ _ _ _ _ q474 q479 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q950 := Oom.fuse_both _ _ _ _ _ _ q949 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q951 := Oom.fuse_pos _ _ _ _ _ _ q950 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q948
                                              let q952 := @Oom.L (@Finset.sum ((Fin q4 × q3.Site) × Fin (spool f)) ℕ _ (@Finset.univ ((Fin q4 × q3.Site) × Fin (spool f)) (Fintype.ofFinite ((Fin q4 × q3.Site) × Fin (spool f)))) (fun i =>
                                                0 + (0 + 0) + 4 * width Bool))
                                              have q953 := Oom.fuse_left _ _ _ _ _ _ q469 q479 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q954 := Oom.fuse_cancel _ _ _ _ _ _ q953 q952 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q955 := Oom.fuse_both _ _ _ _ _ _ q954 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                              have q956 := Oom.fuse_neg _ _ _ _ _ _ q955 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q951
                                              have q957 := @Oom.sum_bound ((Fin q4 × q3.Site) × Fin (spool f)) (Fintype.ofFinite ((Fin q4 × q3.Site) × Fin (spool f))) (fun i => 0 + (0 + 0) + 4 * width Bool)
                                              have q958 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q952 (Oom.dot (Int.ofNat 1) q479 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q957) q956
                                              have q959 := Oom.fuse_cancel _ _ _ _ _ _ q474 q952 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q960 := Oom.fuse_both _ _ _ _ _ _ q959 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q961 := Oom.fuse_pos _ _ _ _ _ _ q960 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q958)
                                              have q962 := Oom.fuse_left _ _ _ _ _ _ q469 q952 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q963 := Oom.fuse_cancel _ _ _ _ _ _ q962 q467 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q964 := Oom.fuse_both _ _ _ _ _ _ q963 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                                              have q965 := Oom.fuse_neg _ _ _ _ _ _ q964 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q961
                                              have q966 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q467 (Oom.dot (Int.ofNat 1) q952 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q8 _
                                                (@Oom.eq_le q8 _ rfl)) q965
                                              have q967 := Oom.fuse_pos _ _ _ _ _ _ q476 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q966)
                                              have q968 := Oom.fuse_neg _ _ _ _ _ _ q472 rfl rfl rfl false false q967
                                              have q969 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q444 (Oom.dot (Int.ofNat 1) q467 Oom.dotZ)))) _ _ (And.right q466) q968
                                                (@Oom.FM.Forward.constImp _ _ q906)
                                              let q971 := 1 + q14
                                              let q972 := 2 ^ shield 1000100 * q971
                                              let q973 := Oom.L q972
                                              let q974 := Oom.dot (Int.ofNat 1000101) Oom.dotU (Oom.dot (Int.negSucc 0) q973 q445)
                                              let q976 := Oom.dot (Int.ofNat 1) q973 q424
                                              let q977 := Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.ofNat 1) q973 (Oom.dot (Int.negSucc 103) q147 (Oom.dot (Int.negSucc 9999) q94 (Oom.dot (Int.ofNat 1) q355 q22))))
                                              let q978 := Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.ofNat 1) q973 (Oom.dot (Int.negSucc 103) q147 (Oom.dot (Int.negSucc 9998) q94 (Oom.dot (Int.ofNat 1) q283 q22))))
                                              let q979 := Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.ofNat 1) q973 (Oom.dot (Int.negSucc 103) q147 (Oom.dot (Int.negSucc 9998) q94 q22)))
                                              have q988 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                                              have q989 := Oom.fuse_cancel _ _ _ _ _ _ q988 q18 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q990 := Oom.fuse_right _ _ _ _ _ _ q989 q64 (Int.ofNat 1002) (Int.ofNat 501) rfl
                                              have q991 := Oom.fuse_left _ _ _ _ _ _ q990 q94 (Int.negSucc 9999) (Int.negSucc 4999) rfl
                                              have q992 := Oom.fuse_cancel _ _ _ _ _ _ q991 q147 (Int.negSucc 103) (Int.ofNat 104) rfl
                                              have q993 := Oom.fuse_cancel _ _ _ _ _ _ q992 q973 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q994 := Oom.fuse_both _ _ _ _ _ _ q993 Oom.dotU (Int.ofNat 3) (Int.ofNat 1000101) (Int.ofNat 500052) rfl
                                              have q996 := Oom.fuse_left _ _ _ _ _ _ q457 q355 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q997 := Oom.fuse_left _ _ _ _ _ _ q996 q94 (Int.negSucc 9999) (Int.negSucc 9999) (@Eq.refl ℤ (Int.negSucc 9999))
                                              have q998 := Oom.fuse_cancel _ _ _ _ _ _ q997 q147 (Int.negSucc 103) (Int.ofNat 104) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q999 := Oom.fuse_cancel _ _ _ _ _ _ q998 q973 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1000 := Oom.fuse_both _ _ _ _ _ _ q999 Oom.dotU (Int.ofNat 14) (Int.ofNat 1000101) (Int.ofNat 1000115) rfl
                                              have q1002 := Oom.fuse_left _ _ _ _ _ _ q225 q283 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1003 := Oom.fuse_right _ _ _ _ _ _ q1002 q64 (Int.ofNat 1002) (Int.ofNat 1002) rfl
                                              have q1004 := Oom.fuse_left _ _ _ _ _ _ q1003 q94 (Int.negSucc 9998) (Int.negSucc 9998) (@Eq.refl ℤ (Int.negSucc 9998))
                                              have q1005 := Oom.fuse_cancel _ _ _ _ _ _ q1004 q147 (Int.negSucc 103) (Int.ofNat 104) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1006 := Oom.fuse_cancel _ _ _ _ _ _ q1005 q973 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1007 := Oom.fuse_both _ _ _ _ _ _ q1006 Oom.dotU (Int.ofNat 19) (Int.ofNat 1000101) (Int.ofNat 1000120) rfl
                                              have q1009 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
                                              have q1010 := Oom.fuse_cancel _ _ _ _ _ _ q1009 q18 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1011 := Oom.fuse_right _ _ _ _ _ _ q1010 q64 (Int.ofNat 1002) (Int.ofNat 334) rfl
                                              have q1012 := Oom.fuse_left _ _ _ _ _ _ q1011 q94 (Int.negSucc 9998) (Int.negSucc 3332) rfl
                                              have q1013 := Oom.fuse_cancel _ _ _ _ _ _ q1012 q147 (Int.negSucc 103) (Int.ofNat 104) rfl
                                              have q1014 := Oom.fuse_cancel _ _ _ _ _ _ q1013 q973 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1015 := Oom.fuse_both _ _ _ _ _ _ q1014 Oom.dotU (Int.ofNat 12) (Int.ofNat 1000101) (Int.ofNat 333371) rfl
                                              have q1019 := fun (q970 : Oom.Miss false q974 → False) (q975 : Oom.Miss true q448 → Oom.Miss true q425 → Oom.Miss true (Oom.dot
                                                (Int.ofNat 3) Oom.dotU q976) → Oom.Miss true q977 → Oom.Miss true q978 → Oom.Miss true q979 → False) (q980 : Oom.Miss true q448) (q981 : Oom.Miss true q425) (q982 : Oom.Miss true q376)
                                                (q983 : Oom.Miss true q377) (q984 : Oom.Miss true q378) (q985 : Oom.Miss true q379) => have q1017 := (fun (q987 : Oom.Holds false q974) =>
                                                have q995 := (Oom.fuse_pos _ _ _ _ _ _ q994 rfl rfl rfl true _ q982 q987 :); have q1001 := (Oom.fuse_pos _ _ _ _ _ _ q1000 rfl rfl rfl true _ q983 q987 :);
                                                have q1008 := (Oom.fuse_pos _ _ _ _ _ _ q1007 rfl rfl rfl true _ q984 q987 :); have q1016 := (Oom.fuse_pos _ _ _ _ _ _ q1015 rfl rfl rfl true _ q985 q987 :);
                                                (q975 q980 q981 q995 q1001 q1008 q1016 :) :); (Oom.pivot _ _ (fun (q986 : Oom.Miss false q974) => q970 q986) q1017 :)
                                              let q1021 := Oom.L q971
                                              have q1024 := fun (q1020 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q973 (Oom.dot (Int.ofNat 1) q1021 (Oom.dot (Int.ofNat 1) (Oom.L
                                                (2 ^ shield 1000100)) Oom.dotZ)))) :)) (q1022 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q973 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _
                                                (@Eq.refl ℕ q972)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q973 _ _ _ (@Oom.Order.step _ _ _ q1021 _ _ rfl) rfl) q1020) q1022
                                              have q1025 := Oom.fuse_left _ _ _ _ _ _ q469 (Oom.L (2 ^ shield 1000100) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1026 := Oom.fuse_left _ _ _ _ _ _ q1025 q1021 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q1027 := Oom.fuse_cancel _ _ _ _ _ _ q1026 q973 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1028 := Oom.fuse_both _ _ _ _ _ _ q1027 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000101) (Int.negSucc 1000100) (@Eq.refl ℤ (Int.negSucc 1000100))
                                              have q1029 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 1000100 :))
                                              have q1030 := And.left (Oom.Laws.V_num _ _ (shield_eq 1000100))
                                              have q1031 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1000100) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000100)) Oom.dotZ)) q1030
                                              have q1032 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.V (shield 1000100)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1033 := Oom.fuse_both _ _ _ _ _ _ q1032 Oom.dotU (Int.negSucc 1000099) (Int.ofNat 1000100) (Int.ofNat 0) rfl
                                              have q1034 := Oom.fuse_pos _ _ _ _ _ _ q1033 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1031
                                              have q1035 := Oom.fuse_left _ _ _ _ _ _ q52 (Oom.V (shield 1000100)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1036 := Oom.fuse_cancel _ _ _ _ _ _ q1035 (Oom.L (2 ^ shield 1000100) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1037 := Oom.fuse_both _ _ _ _ _ _ q1036 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000100) (Int.negSucc 1000099) (@Eq.refl ℤ (Int.negSucc 1000099))
                                              have q1038 := Oom.fuse_neg _ _ _ _ _ _ q1037 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1034
                                              have q1039 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1000100)) (Oom.dot (Int.ofNat 1) (Oom.V
                                                (shield 1000100)) Oom.dotZ))) :) _ q1029 q1038
                                              have q1040 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.L (2 ^ shield 1000100) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1041 := Oom.fuse_both _ _ _ _ _ _ q1040 Oom.dotU (Int.negSucc 1000099) (Int.ofNat 1000100) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1042 := Oom.fuse_pos _ _ _ _ _ _ q1041 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1039)
                                              have q1043 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q971))
                                              have q1044 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000)
                                              have q1045 := Oom.fuse_cancel _ _ _ _ _ _ q1044 q18 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1046 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000001001999999999999999999999999999999999999)
                                              have q1047 := Oom.fuse_both _ _ _ _ _ _ q1045 Oom.dotU (Int.negSucc 104000000000000000000000000000000000000000000000000001001999999999999999999999999999999999999) (Int.ofNat 0)
                                                (Int.negSucc 0) q1046
                                              have q1048 := Oom.fuse_pos _ _ _ _ _ _ q1047 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q727
                                              have q1049 := Oom.fuse_both _ _ _ _ _ _ q827 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999)
                                                (Int.negSucc 104000000000000000000000000000000000000000000000000001001999999999999999999999999999999999999) rfl
                                              have q1050 := Oom.fuse_pos _ _ _ _ _ _ q1049 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1048 q590
                                              have q1051 := Oom.fuse_both _ _ _ _ _ _ q823 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q1052 := Oom.fuse_pos _ _ _ _ _ _ q1051 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1050 q595
                                              have q1053 := Oom.fuse_both _ _ _ _ _ _ q837 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q1054 := Oom.fuse_pos _ _ _ _ _ _ q1053 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1052 q697
                                              have q1055 := Oom.fuse_both _ _ _ _ _ _ q817 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q1056 := Oom.fuse_pos _ _ _ _ _ _ q1055 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1054 q699
                                              have q1057 := Oom.fuse_cancel _ _ _ _ _ _ q492 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1058 := Oom.fuse_both _ _ _ _ _ _ q1057 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1059 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                                              have q1060 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q1059
                                              have q1061 := Oom.fuse_pos _ _ _ _ _ _ q1058 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1056 q1060
                                              have q1062 := Oom.fuse_left _ _ _ _ _ _ q469 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1063 := Oom.fuse_cancel _ _ _ _ _ _ q1062 q1021 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1064 := Oom.fuse_both _ _ _ _ _ _ q1063 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1065 := Oom.fuse_neg _ _ _ _ _ _ q1064 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1061
                                              have q1066 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1021 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1021 q482))) _ q1043 q1065 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ q482 q445 _ q486 q1021 _ _
                                                (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q855)
                                              have q1067 := Oom.fuse_left _ _ _ _ _ _ q474 (Oom.L (2 ^ shield 1000100) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1068 := Oom.fuse_cancel _ _ _ _ _ _ q1067 q1021 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1069 := Oom.fuse_both _ _ _ _ _ _ q1068 Oom.dotU (Int.negSucc 1000100) (Int.ofNat 1) (Int.negSucc 1000099) (@Eq.refl ℤ (Int.negSucc 1000099))
                                              have q1070 := Oom.fuse_pos _ _ _ _ _ _ q1069 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1042 (Oom.FM.Forward.toHolds _ _ q1066)
                                              have q1071 := Oom.fuse_neg _ _ _ _ _ _ q1028 rfl rfl rfl false false q1070
                                              have q1072 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001002000000000000000000000000000001000102)
                                              have q1073 := Oom.fuse_cancel _ _ _ _ _ _ q1072 q18 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1074 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000001002000000000000000000000000000001000101)
                                              have q1075 := Oom.fuse_both _ _ _ _ _ _ q1073 Oom.dotU (Int.negSucc 104000000000000000000000000000000000000000000000000001002000000000000000000000000000001000101) (Int.ofNat 0)
                                                (Int.negSucc 0) q1074
                                              have q1076 := Oom.fuse_pos _ _ _ _ _ _ q1075 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q727
                                              have q1077 := Oom.fuse_both _ _ _ _ _ _ q827 Oom.dotU (Int.negSucc 1000101) (Int.negSucc 999999999999999999)
                                                (Int.negSucc 104000000000000000000000000000000000000000000000000001002000000000000000000000000000001000101) rfl
                                              have q1078 := Oom.fuse_pos _ _ _ _ _ _ q1077 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1076 q590
                                              have q1079 := Oom.fuse_both _ _ _ _ _ _ q823 Oom.dotU (Int.negSucc 1000101) (Int.ofNat 0) (Int.negSucc 1000101) rfl
                                              have q1080 := Oom.fuse_pos _ _ _ _ _ _ q1079 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1078 q595
                                              have q1081 := Oom.fuse_both _ _ _ _ _ _ q837 Oom.dotU (Int.negSucc 1000101) (Int.ofNat 0) (Int.negSucc 1000101) rfl
                                              have q1082 := Oom.fuse_pos _ _ _ _ _ _ q1081 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1080 q697
                                              have q1083 := Oom.fuse_both _ _ _ _ _ _ q817 Oom.dotU (Int.negSucc 1000101) (Int.ofNat 0) (Int.negSucc 1000101) rfl
                                              have q1084 := Oom.fuse_pos _ _ _ _ _ _ q1083 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1082 q699
                                              have q1085 := Oom.fuse_cancel _ _ _ _ _ _ q469 q973 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1086 := Oom.fuse_both _ _ _ _ _ _ q1085 Oom.dotU (Int.negSucc 0) (Int.ofNat 1000101) (Int.negSucc 1000101) (@Eq.refl ℤ (Int.negSucc 1000101))
                                              have q1087 := Oom.fuse_neg _ _ _ _ _ _ q1086 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1084
                                              let q1090 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (1 + width Bool)) q976)
                                              have q1100 := Oom.fuse_left _ _ _ _ _ _ q490 q94 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                              have q1101 := Oom.fuse_left _ _ _ _ _ _ q1100 q147 (Int.negSucc 103) (Int.negSucc 103) rfl
                                              have q1102 := Oom.fuse_left _ _ _ _ _ _ q1101 q973 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q1103 := Oom.fuse_cancel _ _ _ _ _ _ q1102 (Oom.L (1 + width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1104 := Oom.fuse_both _ _ _ _ _ _ q1103 Oom.dotU (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 3) rfl
                                              have q1107 := fun (q1088 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (1 + width Bool)) Oom.dotZ)) → False)
                                                (q1089 : Oom.Miss true q448 → Oom.Miss true q425 → Oom.Miss true q1090 → Oom.Miss true q977 → Oom.Miss true q978 → Oom.Miss true q979 → False) (q1091 : Oom.Miss true q448)
                                                (q1092 : Oom.Miss true q425) (q1093 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU q976)) (q1094 : Oom.Miss true q977) (q1095 : Oom.Miss true q978) (q1096 : Oom.Miss true q979) =>
                                                have q1098 := (fun (q1097 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (1 + width Bool)) Oom.dotZ))) => q1088 q1097 :); have q1106 := (fun
                                                (q1099 : Oom.Holds false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (1 + width Bool)) Oom.dotZ))) =>
                                                have q1105 := (Oom.fuse_pos _ _ _ _ _ _ q1104 rfl rfl rfl true _ q1093 q1099 :); (q1089 q1091 q1092 q1105 q1094 q1095 q1096 :) :); (Oom.pivot _ _ q1098 q1106 :)
                                              have q1108 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + width Bool))
                                              have q1109 := Oom.fuse_left _ _ _ _ _ _ q52 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1110 := Oom.fuse_cancel _ _ _ _ _ _ q1109 (Oom.L (1 + width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1111 := Oom.fuse_both _ _ _ _ _ _ q1110 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) rfl
                                              have q1112 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1113 := Oom.fuse_both _ _ _ _ _ _ q1112 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q1114 := Oom.fuse_pos _ _ _ _ _ _ q1113 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q875)
                                              have q1115 := Oom.fuse_neg _ _ _ _ _ _ q1111 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1114
                                              have q1116 := Oom.fuse_cancel _ _ _ _ _ _ q868 (Oom.L (1 + width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1117 := Oom.fuse_both _ _ _ _ _ _ q1116 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) rfl
                                              have q1118 := Oom.fuse_neg _ _ _ _ _ _ q1117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q873
                                              have q1119 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (1 + width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false
                                                (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (1 + width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L (width Bool)) Oom.dotZ)))) _ (And.left q1108) q1118 q1115
                                              let q1121 := Nat.clog 2 q497
                                              let q1122 := Oom.L q1121
                                              let q1123 := Oom.dot (Int.ofNat 1) q355 Oom.dotZ
                                              let q1124 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1122 q1123)
                                              let q1126 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1122 q976)
                                              have q1136 := Oom.fuse_right _ _ _ _ _ _ q490 q355 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1137 := Oom.fuse_left _ _ _ _ _ _ q1136 q94 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                              have q1138 := Oom.fuse_left _ _ _ _ _ _ q1137 q147 (Int.negSucc 103) (Int.negSucc 103) (@Eq.refl ℤ (Int.negSucc 103))
                                              have q1139 := Oom.fuse_left _ _ _ _ _ _ q1138 q973 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q1140 := Oom.fuse_cancel _ _ _ _ _ _ q1139 q1122 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1141 := Oom.fuse_both _ _ _ _ _ _ q1140 Oom.dotU (Int.ofNat 3) (Int.ofNat 1) (Int.ofNat 4) rfl
                                              have q1145 := fun (q1120 : Oom.Miss false q1124 → False)
                                                (q1125 : Oom.Miss true q448 → Oom.Miss true q425 → Oom.Miss true q1090 → Oom.Miss true q1126 → Oom.Miss true q977 → Oom.Miss true q978 → Oom.Miss true q979 → False)
                                                (q1127 : Oom.Miss true q448) (q1128 : Oom.Miss true q425) (q1129 : Oom.Miss true q1090) (q1130 : Oom.Miss true q977) (q1131 : Oom.Miss true q978) (q1132 : Oom.Miss true q979) =>
                                                have q1134 := (fun (q1133 : Oom.Miss false q1124) => q1120 q1133 :); have q1142 := (Oom.weaken true true (Int.ofNat 4) (Int.ofNat 14) (Oom.dot (Int.ofNat 1) q973 (Oom.dot
                                                (Int.negSucc 103) q147 (Oom.dot (Int.negSucc 9999) q94 (Oom.dot (Int.ofNat 1) q355 q22)))) rfl q1130 :); have q1144 := (fun (q1135 : Oom.Holds false q1124) =>
                                                have q1143 := (Oom.fuse_pos _ _ _ _ _ _ q1141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1142 q1135 :); (q1125 q1127 q1128 q1129 q1143 q1130 q1131 q1132 :) :);
                                                (Oom.pivot _ _ q1134 q1144 :)
                                              have q1146 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (Nat.card_prod (Fin q4) q3.Site))
                                              have q1147 := Oom.fuse_right _ _ _ _ _ _ q52 q355 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              let q1148 := Oom.L (Nat.clog 2 q518)
                                              have q1149 := Oom.fuse_left _ _ _ _ _ _ q1147 q1148 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1150 := Oom.fuse_cancel _ _ _ _ _ _ q1149 q1122 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1151 := Oom.fuse_both _ _ _ _ _ _ q1150 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q1152 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 q516 + Nat.clog 2 q517))
                                              have q1153 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (@Base.P_m c.k c.M g.toBase))
                                              have q1154 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (@P_upper c g))
                                              have q1155 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
                                              have q1156 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.R0))
                                              have q1157 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (2 ^ c.R0))) q1123) :) q1156
                                              have q1158 := Oom.fuse_cancel _ _ _ _ _ _ q58 q355 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1159 := Oom.fuse_cancel _ _ _ _ _ _ q1158 (Oom.L (Nat.clog 2 (2 ^ c.R0)) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1160 := Oom.fuse_both _ _ _ _ _ _ q1159 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1161 := Oom.fuse_pos _ _ _ _ _ _ q1160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1157
                                              have q1162 := Oom.fuse_left _ _ _ _ _ _ q1147 (Oom.L (Nat.clog 2 (2 ^ c.R0)) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1163 := Oom.fuse_cancel _ _ _ _ _ _ q1162 (Oom.L (Nat.clog 2 c.r0)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1164 := Oom.fuse_both _ _ _ _ _ _ q1163 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1165 := Oom.fuse_neg _ _ _ _ _ _ q1164 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1161
                                              have q1166 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.r0)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2
                                                (2 ^ c.R0))) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ q1155) q1165
                                              have q1167 := Oom.fuse_cancel _ _ _ _ _ _ q1158 (Oom.L (Nat.clog 2 c.r0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1168 := Oom.fuse_both _ _ _ _ _ _ q1167 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q1169 := Oom.fuse_pos _ _ _ _ _ _ q1168 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1166)
                                              have q1170 := Oom.fuse_left _ _ _ _ _ _ q1147 (Oom.L (Nat.clog 2 c.r0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1171 := Oom.fuse_cancel _ _ _ _ _ _ q1170 (Oom.L (Nat.clog 2 q558)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1172 := Oom.fuse_both _ _ _ _ _ _ q1171 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1173 := Oom.fuse_neg _ _ _ _ _ _ q1172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1169
                                              let q1174 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 c.r0)) Oom.dotZ
                                              have q1175 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q558)) q1174))) _ q1154 q1173
                                              have q1176 := Oom.fuse_cancel _ _ _ _ _ _ q1158 (Oom.L (Nat.clog 2 q558)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1177 := Oom.fuse_both _ _ _ _ _ _ q1176 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q1178 := Oom.fuse_pos _ _ _ _ _ _ q1177 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1175)
                                              have q1179 := Oom.fuse_left _ _ _ _ _ _ q1147 (Oom.L (Nat.clog 2 q558)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1180 := Oom.fuse_cancel _ _ _ _ _ _ q1179 (Oom.L (Nat.clog 2 q4)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1181 := Oom.fuse_both _ _ _ _ _ _ q1180 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1182 := Oom.fuse_neg _ _ _ _ _ _ q1181 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1178
                                              let q1183 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q558)) Oom.dotZ
                                              have q1184 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q4)) q1183))) _ q1153 q1182
                                              have q1185 := Oom.fuse_cancel _ _ _ _ _ _ q1158 (Oom.L (Nat.clog 2 q4)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1186 := Oom.fuse_both _ _ _ _ _ _ q1185 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q1187 := Oom.fuse_pos _ _ _ _ _ _ q1186 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1184)
                                              have q1188 := Oom.fuse_left _ _ _ _ _ _ q1147 (Oom.L (Nat.clog 2 q4)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              let q1189 := Oom.L (Nat.clog 2 q516)
                                              have q1190 := Oom.fuse_cancel _ _ _ _ _ _ q1188 q1189 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1191 := Oom.fuse_both _ _ _ _ _ _ q1190 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1192 := Oom.fuse_neg _ _ _ _ _ _ q1191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1187
                                              have q1193 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1189 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q4)) Oom.dotZ)))) _
                                                (@Oom.Laws.L_leRow _ _ (@Oom.Push.cLog q516 q4 (Oom.eq_le _ _ (Nat.card_fin q4)))) q1192
                                              have q1194 := Oom.fuse_cancel _ _ _ _ _ _ q1158 q1189 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1195 := Oom.fuse_both _ _ _ _ _ _ q1194 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q1196 := Oom.fuse_pos _ _ _ _ _ _ q1195 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1193)
                                              have q1197 := Oom.fuse_left _ _ _ _ _ _ q1147 q1189 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              let q1198 := Oom.L (Nat.clog 2 q516 + Nat.clog 2 q517)
                                              have q1199 := Oom.fuse_cancel _ _ _ _ _ _ q1197 q1198 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1200 := Oom.fuse_both _ _ _ _ _ _ q1199 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1201 := Oom.fuse_neg _ _ _ _ _ _ q1200 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1196
                                              let q1202 := Oom.L (Nat.clog 2 q517)
                                              have q1203 := Oom.Push.cLog _ _ (@Base.P_site c.k c.M g.toBase)
                                              have q1204 := Oom.fuse_cancel _ _ _ _ _ _ q1179 q1202 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1205 := Oom.fuse_both _ _ _ _ _ _ q1204 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1206 := Oom.fuse_neg _ _ _ _ _ _ q1205 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1178
                                              have q1207 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1202 q1183))) _ (Oom.Laws.L_leRow _ _ q1203) q1206
                                              have q1208 := Oom.fuse_cancel _ _ _ _ _ _ q1158 q1202 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1209 := Oom.fuse_both _ _ _ _ _ _ q1208 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q1210 := Oom.fuse_pos _ _ _ _ _ _ q1209 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1207)
                                              have q1211 := Oom.fuse_left _ _ _ _ _ _ q1147 q1202 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1212 := Oom.fuse_cancel _ _ _ _ _ _ q1211 q1198 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1213 := Oom.fuse_both _ _ _ _ _ _ q1212 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1214 := Oom.fuse_neg _ _ _ _ _ _ q1213 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1210
                                              have q1215 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1198 (Oom.dot (Int.ofNat 1) q1189 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1198 (Oom.dot (Int.ofNat 1) q1202 Oom.dotZ)))) _ (And.left q1152) q1201 q1214
                                              have q1216 := Oom.fuse_cancel _ _ _ _ _ _ q1158 q1198 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1217 := Oom.fuse_both _ _ _ _ _ _ q1216 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                              have q1218 := Oom.fuse_pos _ _ _ _ _ _ q1217 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1215)
                                              have q1219 := Oom.fuse_left _ _ _ _ _ _ q1147 q1198 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1220 := Oom.fuse_cancel _ _ _ _ _ _ q1219 q1148 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1221 := Oom.fuse_both _ _ _ _ _ _ q1220 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q1222 := Oom.fuse_neg _ _ _ _ _ _ q1221 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1218
                                              have q1223 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1148 (Oom.dot (Int.ofNat 1) q1198 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                (@Oom.C.mul q516 q517)) q1222
                                              have q1224 := Oom.fuse_cancel _ _ _ _ _ _ q1158 q1148 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1225 := Oom.fuse_both _ _ _ _ _ _ q1224 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                                              have q1226 := Oom.fuse_pos _ _ _ _ _ _ q1225 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1223)
                                              have q1227 := Oom.fuse_neg _ _ _ _ _ _ q1151 rfl rfl rfl false false q1226
                                              have q1228 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1122 (Oom.dot (Int.ofNat 1) q1148 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1146) q1227
                                              let q1230 := Oom.L (Nat.clog 2 c.h)
                                              let q1231 := Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1230 (Oom.dot (Int.ofNat 1) q94 q307))
                                              have q1243 := Oom.fuse_right _ _ _ _ _ _ q490 q283 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1244 := Oom.fuse_both _ _ _ _ _ _ q1243 q94 (Int.negSucc 9999) (Int.ofNat 1) (Int.negSucc 9998) rfl
                                              have q1245 := Oom.fuse_left _ _ _ _ _ _ q1244 q147 (Int.negSucc 103) (Int.negSucc 103) (@Eq.refl ℤ (Int.negSucc 103))
                                              have q1246 := Oom.fuse_left _ _ _ _ _ _ q1245 q973 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q1247 := Oom.fuse_cancel _ _ _ _ _ _ q1246 q1230 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1248 := Oom.fuse_both _ _ _ _ _ _ q1247 Oom.dotU (Int.ofNat 5) (Int.ofNat 14) (Int.ofNat 19) rfl
                                              have q1251 := fun (q1229 : Oom.Miss false q1231 → False) (q1232 : Oom.Miss true q448 → Oom.Miss true q425 → Oom.Miss true q1090 → Oom.Miss true q1126 → Oom.Miss true q977 → Oom.Miss true
                                                (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1230 q976)) → Oom.Miss true q979 → False) (q1233 : Oom.Miss true q448) (q1234 : Oom.Miss true q425) (q1235 : Oom.Miss true q1090)
                                                (q1236 : Oom.Miss true q1126) (q1237 : Oom.Miss true q977) (q1238 : Oom.Miss true q978) (q1239 : Oom.Miss true q979) => have q1241 := (fun (q1240 : Oom.Miss false q1231) => q1229 q1240 :);
                                                have q1250 := (fun (q1242 : Oom.Holds false q1231) => have q1249 := (Oom.fuse_pos _ _ _ _ _ _ q1248 rfl rfl rfl true _ q1238 q1242 :); (q1232 q1233 q1234 q1235 q1236 q1237 q1249 q1239 :) :);
                                                (Oom.pivot _ _ q1241 q1250 :)
                                              have q1252 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.h_eq c)))
                                              have q1253 := Oom.fuse_right _ _ _ _ _ _ q52 q283 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1254 := Oom.fuse_right _ _ _ _ _ _ q1253 q94 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              let q1255 := Oom.L (Nat.clog 2 (c.p ^ shield 10000))
                                              have q1256 := Oom.fuse_left _ _ _ _ _ _ q1254 q1255 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1257 := Oom.fuse_cancel _ _ _ _ _ _ q1256 q1230 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1258 := Oom.fuse_both _ _ _ _ _ _ q1257 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) rfl
                                              have q1259 := Oom.fuse_cancel _ _ _ _ _ _ q58 q283 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1260 := Oom.fuse_cancel _ _ _ _ _ _ q1259 q94 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1261 := Oom.fuse_cancel _ _ _ _ _ _ q1260 q1255 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1262 := Oom.fuse_both _ _ _ _ _ _ q1261 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              let q1264 := Oom.L (Nat.clog 2 c.p * shield 10000)
                                              let q1265 := Oom.L (Nat.clog 2 c.p)
                                              have q1268 := fun (q1263 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1264 (Oom.dot (Int.ofNat 1) (Oom.L (shield 10000)) (Oom.dot (Int.ofNat 1) q1265 Oom.dotZ)))))
                                                (q1266 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1264 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _
                                                (@Oom.Order.ins _ q1264 _ _ _ (@Oom.Order.step _ _ q1265 _ _ _ rfl) rfl) q1263) q1266
                                              have q1269 := Oom.fuse_left _ _ _ _ _ _ q1254 q1265 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1270 := Oom.fuse_left _ _ _ _ _ _ q1269 (Oom.L (shield 10000)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q1271 := Oom.fuse_cancel _ _ _ _ _ _ q1270 q1264 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1272 := Oom.fuse_both _ _ _ _ _ _ q1271 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
                                              have q1273 := Oom.fuse_left _ _ _ _ _ _ q58 q283 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1274 := Oom.fuse_left _ _ _ _ _ _ q1273 q94 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1275 := Oom.fuse_left _ _ _ _ _ _ q1274 q1265 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1276 := Oom.fuse_cancel _ _ _ _ _ _ q1275 (Oom.L (shield 10000)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1277 := Oom.fuse_both _ _ _ _ _ _ q1276 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) rfl
                                              have q1278 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.p_eq c)))
                                              have q1279 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dp))
                                              have q1280 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.dp_eq c))
                                              let q1282 := Oom.L (c.M * c.S)
                                              let q1283 := Oom.L c.S
                                              have q1285 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.M * c.S))
                                              have q1287 := fun (q1281 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1282 (Oom.dot (Int.ofNat 1) q1283 q307)))) (q1284 : Oom.Miss false (Oom.dot
                                                (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1282 Oom.dotZ))) => And.left q1285 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1282 _ _ _
                                                (@Oom.Order.step _ _ q283 q1283 _ q307 rfl) rfl) q1281) q1284
                                              have q1288 := Oom.fuse_cancel _ _ _ _ _ _ q52 q283 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1289 := Oom.fuse_right _ _ _ _ _ _ q1288 q94 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1290 := Oom.fuse_left _ _ _ _ _ _ q1289 q1283 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1291 := Oom.fuse_cancel _ _ _ _ _ _ q1290 q1282 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1292 := Oom.fuse_both _ _ _ _ _ _ q1291 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q1293 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.S_eq c))
                                              have q1294 := Oom.fuse_right _ _ _ _ _ _ q52 q94 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1295 := Oom.fuse_left _ _ _ _ _ _ q1294 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1296 := Oom.fuse_cancel _ _ _ _ _ _ q1295 q1283 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1297 := Oom.fuse_both _ _ _ _ _ _ q1296 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1298 := Oom.fuse_cancel _ _ _ _ _ _ q58 q94 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1299 := Oom.fuse_cancel _ _ _ _ _ _ q1298 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1300 := Oom.fuse_both _ _ _ _ _ _ q1299 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q1301 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dS :))
                                              have q1302 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dS)) (Oom.dot (Int.ofNat 1) q94 Oom.dotZ)) :) q1301
                                              have q1303 := Oom.fuse_pos _ _ _ _ _ _ q1300 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1302
                                              have q1304 := Oom.fuse_neg _ _ _ _ _ _ q1297 rfl rfl rfl false false q1303
                                              have q1305 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1283 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dS)) Oom.dotZ))) :) _ q1293 q1304
                                              have q1306 := Oom.fuse_cancel _ _ _ _ _ _ q1298 q1283 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1307 := Oom.fuse_both _ _ _ _ _ _ q1306 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q1308 := Oom.fuse_pos _ _ _ _ _ _ q1307 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1305)
                                              have q1309 := Oom.fuse_neg _ _ _ _ _ _ q1292 rfl rfl rfl false false q1308
                                              have q1310 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
                                              have q1311 := Oom.fuse_right _ _ _ _ _ _ q1310 q34 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                              have q1312 := Oom.fuse_left _ _ _ _ _ _ q1311 q283 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q1313 := Oom.fuse_cancel _ _ _ _ _ _ q1312 q64 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1314 := Oom.fuse_both _ _ _ _ _ _ q1313 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                              have q1315 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20)
                                              have q1316 := Oom.fuse_left _ _ _ _ _ _ q1315 q34 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 49999999999999999999999999999999999999999999999999999) rfl
                                              have q1317 := Oom.fuse_cancel _ _ _ _ _ _ q1316 q283 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1318 := Oom.fuse_both _ _ _ _ _ _ q1317 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 59))
                                              have q1319 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000000000000000000000) (Int.ofNat 50000000000000000000000000000000000000000000000000000000000000000000003)
                                              have q1320 := Oom.fuse_cancel _ _ _ _ _ _ q1319 q34 (Int.negSucc 49999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1321 := @Eq.refl ℤ (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000002)
                                              have q1322 := Oom.fuse_both _ _ _ _ _ _ q1320 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1321
                                              have q1323 := Oom.fuse_pos _ _ _ _ _ _ q1322 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q590
                                              have q1326 := fun (q1324 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q283 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))) =>
                                                Oom.Laws.L_leRow _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q283 _ _ rfl) q1324)
                                              have q1327 := Oom.fuse_left _ _ _ _ _ _ q52 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1328 := Oom.fuse_cancel _ _ _ _ _ _ q1327 q283 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1329 := Oom.fuse_both _ _ _ _ _ _ q1328 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                                              have q1330 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1331 := Oom.fuse_both _ _ _ _ _ _ q1330 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
                                              have q1332 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
                                              have q1333 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) q1332
                                              have q1334 := Oom.fuse_pos _ _ _ _ _ _ q1331 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1333
                                              have q1335 := Oom.fuse_neg _ _ _ _ _ _ q1329 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1334
                                              have q1336 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1326 q1335)
                                              have q1337 := Oom.fuse_pos _ _ _ _ _ _ q1318 rfl rfl rfl true _ q1323 q1336
                                              have q1338 := Oom.fuse_pos _ _ _ _ _ _ q1314 rfl rfl rfl true _ q1337 q595
                                              have q1339 := Oom.fuse_right _ _ _ _ _ _ q1273 q64 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                                              have q1340 := Oom.fuse_cancel _ _ _ _ _ _ q1339 q94 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1341 := Oom.fuse_both _ _ _ _ _ _ q1340 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q1342 := Oom.fuse_pos _ _ _ _ _ _ q1341 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1338 q697
                                              have q1343 := Oom.fuse_cancel _ _ _ _ _ _ q1254 q1282 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1344 := Oom.fuse_both _ _ _ _ _ _ q1343 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q1345 := Oom.fuse_neg _ _ _ _ _ _ q1344 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1342
                                              have q1346 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1287 q1309 q1345)
                                              have q1347 := Oom.fuse_cancel _ _ _ _ _ _ q1260 q1282 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1348 := Oom.fuse_both _ _ _ _ _ _ q1347 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1349 := Oom.fuse_pos _ _ _ _ _ _ q1348 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1346
                                              have q1350 := Oom.fuse_left _ _ _ _ _ _ q1254 q1282 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1351 := Oom.fuse_cancel _ _ _ _ _ _ q1350 (Oom.L c.dp) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1352 := Oom.fuse_both _ _ _ _ _ _ q1351 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1353 := Oom.fuse_neg _ _ _ _ _ _ q1352 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1349
                                              have q1354 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dp) (Oom.dot (Int.ofNat 1) q1282 Oom.dotZ)))) _ q1280 q1353
                                              have q1355 := Oom.fuse_cancel _ _ _ _ _ _ q1260 (Oom.L c.dp) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1356 := Oom.fuse_both _ _ _ _ _ _ q1355 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1357 := Oom.fuse_pos _ _ _ _ _ _ q1356 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1354)
                                              let q1358 := Oom.L (Nat.clog 2 (2 ^ c.dp))
                                              have q1359 := Oom.fuse_left _ _ _ _ _ _ q1254 (Oom.L c.dp) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1360 := Oom.fuse_cancel _ _ _ _ _ _ q1359 q1358 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1361 := Oom.fuse_both _ _ _ _ _ _ q1360 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1362 := Oom.fuse_neg _ _ _ _ _ _ q1361 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1357
                                              have q1363 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1358 (Oom.dot (Int.ofNat 1) (Oom.L c.dp) Oom.dotZ)))) _ q1279 q1362
                                              have q1364 := Oom.fuse_cancel _ _ _ _ _ _ q1260 q1358 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1365 := Oom.fuse_both _ _ _ _ _ _ q1364 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1366 := Oom.fuse_pos _ _ _ _ _ _ q1365 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1363)
                                              have q1367 := Oom.fuse_left _ _ _ _ _ _ q1254 q1358 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1368 := Oom.fuse_cancel _ _ _ _ _ _ q1367 q1265 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1369 := Oom.fuse_both _ _ _ _ _ _ q1368 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1370 := Oom.fuse_neg _ _ _ _ _ _ q1369 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1366
                                              have q1371 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1265 (Oom.dot (Int.ofNat 1) q1358 Oom.dotZ)))) _ q1278 q1370
                                              have q1372 := Oom.fuse_cancel _ _ _ _ _ _ q1260 q1265 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1373 := Oom.fuse_both _ _ _ _ _ _ q1372 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1374 := Oom.fuse_pos _ _ _ _ _ _ q1373 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1371)
                                              have q1375 := Oom.fuse_pos _ _ _ _ _ _ q1277 rfl rfl rfl true _ q1374 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 10000 (@shield_eq _) 14 (@Eq.refl Bool true)))
                                              have q1376 := Oom.fuse_neg _ _ _ _ _ _ q1272 rfl rfl rfl false false q1375
                                              have q1377 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000000000000000000) (Int.ofNat 500000000000000000000000000000000000000000000000000000000000000000000037)
                                              have q1378 := Oom.fuse_cancel _ _ _ _ _ _ q1377 q34 (Int.negSucc 499999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1379 := @Eq.refl ℤ (Int.negSucc 500000000000000000000000000000000000000000000000000000000000000000000036)
                                              have q1380 := Oom.fuse_both _ _ _ _ _ _ q1378 Oom.dotU (Int.negSucc 36) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1379
                                              have q1381 := Oom.fuse_pos _ _ _ _ _ _ q1380 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q590
                                              have q1382 := Oom.fuse_left _ _ _ _ _ _ q988 q34 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 499999999999999999999999999999999999999999999999999999) rfl
                                              have q1383 := Oom.fuse_cancel _ _ _ _ _ _ q1382 q283 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1384 := Oom.fuse_both _ _ _ _ _ _ q1383 Oom.dotU (Int.negSucc 14) (Int.negSucc 58) (Int.negSucc 36) (@Eq.refl ℤ (Int.negSucc 73))
                                              have q1385 := Oom.fuse_pos _ _ _ _ _ _ q1384 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1381 q1336
                                              have q1386 := Oom.fuse_both _ _ _ _ _ _ q1313 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 14) rfl
                                              have q1387 := Oom.fuse_pos _ _ _ _ _ _ q1386 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1385 q595
                                              have q1388 := Oom.fuse_both _ _ _ _ _ _ q1340 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 14) rfl
                                              have q1389 := Oom.fuse_pos _ _ _ _ _ _ q1388 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1387 q697
                                              have q1390 := Oom.fuse_cancel _ _ _ _ _ _ q1254 q1264 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1391 := Oom.fuse_both _ _ _ _ _ _ q1390 Oom.dotU (Int.negSucc 0) (Int.ofNat 14) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
                                              have q1392 := Oom.fuse_neg _ _ _ _ _ _ q1391 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1389
                                              have q1393 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1268 q1376 q1392)
                                              have q1394 := Oom.fuse_cancel _ _ _ _ _ _ q1260 q1264 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1395 := Oom.fuse_both _ _ _ _ _ _ q1394 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1396 := Oom.fuse_pos _ _ _ _ _ _ q1395 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1393
                                              have q1397 := Oom.fuse_left _ _ _ _ _ _ q1254 q1264 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1398 := Oom.fuse_cancel _ _ _ _ _ _ q1397 q1255 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1399 := Oom.fuse_both _ _ _ _ _ _ q1398 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
                                              have q1400 := Oom.fuse_neg _ _ _ _ _ _ q1399 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1396
                                              have q1401 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1255 (Oom.dot (Int.ofNat 1) q1264 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                (@Oom.C.pow _ _)) q1400
                                              have q1402 := Oom.fuse_pos _ _ _ _ _ _ q1262 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1401)
                                              have q1403 := Oom.fuse_neg _ _ _ _ _ _ q1258 rfl rfl rfl false false q1402
                                              have q1404 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1230 (Oom.dot (Int.ofNat 1) q1255 Oom.dotZ)))) _ q1252 q1403
                                              let q1406 := Oom.L (Nat.clog 2 f.d)
                                              let q1407 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1406 (Oom.dot (Int.ofNat 1) q1230 Oom.dotZ))
                                              let q1409 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1406 q976)
                                              have q1420 := Oom.fuse_right _ _ _ _ _ _ q1102 q1230 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1421 := Oom.fuse_cancel _ _ _ _ _ _ q1420 q1406 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1422 := Oom.fuse_both _ _ _ _ _ _ q1421 Oom.dotU (Int.ofNat 5) (Int.ofNat 0) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                                              have q1425 := fun (q1405 : Oom.Miss false q1407 → False)
                                                (q1408 : Oom.Miss true q448 → Oom.Miss true q425 → Oom.Miss true q1090 → Oom.Miss true q1126 → Oom.Miss true q977 → Oom.Miss true q1409 → Oom.Miss true q979 → False)
                                                (q1410 : Oom.Miss true q448) (q1411 : Oom.Miss true q425) (q1412 : Oom.Miss true q1090) (q1413 : Oom.Miss true q1126) (q1414 : Oom.Miss true q977) (q1415 : Oom.Miss true (Oom.dot
                                                (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1230 q976))) (q1416 : Oom.Miss true q979) => have q1418 := (fun (q1417 : Oom.Miss false q1407) => q1405 q1417 :); have q1424 := (fun
                                                (q1419 : Oom.Holds false q1407) => have q1423 := (Oom.fuse_pos _ _ _ _ _ _ q1422 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1415 q1419 :);
                                                (q1408 q1410 q1411 q1412 q1413 q1414 q1423 q1416 :) :); (Oom.pivot _ _ q1418 q1424 :)
                                              have q1426 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (@Focus.d_top c f))
                                              let q1428 := Nat.clog 2 q639
                                              let q1429 := Oom.L q1428
                                              let q1430 := Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q1429 (Oom.dot (Int.ofNat 1) q94 Oom.dotZ))
                                              have q1442 := Oom.fuse_both _ _ _ _ _ _ q490 q94 (Int.negSucc 9999) (Int.ofNat 1) (Int.negSucc 9998) rfl
                                              have q1443 := Oom.fuse_left _ _ _ _ _ _ q1442 q147 (Int.negSucc 103) (Int.negSucc 103) rfl
                                              have q1444 := Oom.fuse_left _ _ _ _ _ _ q1443 q973 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q1445 := Oom.fuse_cancel _ _ _ _ _ _ q1444 q1429 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1446 := Oom.fuse_both _ _ _ _ _ _ q1445 Oom.dotU (Int.ofNat 5) (Int.ofNat 7) (Int.ofNat 12) rfl
                                              have q1449 := fun (q1427 : Oom.Miss false q1430 → False)
                                                (q1431 : Oom.Miss true q448 → Oom.Miss true q425 → Oom.Miss true q1090 → Oom.Miss true q1126 → Oom.Miss true q977 → Oom.Miss true q1409 → Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot
                                                (Int.ofNat 1) q1429 q976)) → False) (q1432 : Oom.Miss true q448) (q1433 : Oom.Miss true q425) (q1434 : Oom.Miss true q1090) (q1435 : Oom.Miss true q1126) (q1436 : Oom.Miss true q977)
                                                (q1437 : Oom.Miss true q1409) (q1438 : Oom.Miss true q979) => have q1440 := (fun (q1439 : Oom.Miss false q1430) => q1427 q1439 :); have q1448 := (fun (q1441 : Oom.Holds false q1430) =>
                                                have q1447 := (Oom.fuse_pos _ _ _ _ _ _ q1446 rfl rfl rfl true _ q1438 q1441 :); (q1431 q1432 q1433 q1434 q1435 q1436 q1437 q1447 :) :); (Oom.pivot _ _ q1440 q1448 :)
                                              let q1451 := Oom.L (Nat.clog 2 c.s * shield 104)
                                              have q1454 := fun (q1450 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1451 (Oom.dot (Int.ofNat 1) (Oom.L (shield 104)) (Oom.dot (Int.ofNat 1) (Oom.L
                                                (Nat.clog 2 c.s)) Oom.dotZ))))) (q1452 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1451 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl)
                                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1451 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1450) q1452
                                              have q1455 := Oom.fuse_left _ _ _ _ _ _ q1294 (Oom.L (Nat.clog 2 c.s)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1456 := Oom.fuse_left _ _ _ _ _ _ q1455 (Oom.L (shield 104)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1457 := Oom.fuse_cancel _ _ _ _ _ _ q1456 q1451 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1458 := Oom.fuse_both _ _ _ _ _ _ q1457 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                              have q1459 := Oom.fuse_left _ _ _ _ _ _ q58 q94 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1460 := Oom.fuse_left _ _ _ _ _ _ q1459 (Oom.L (Nat.clog 2 c.s)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1461 := Oom.fuse_cancel _ _ _ _ _ _ q1460 (Oom.L (shield 104)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1462 := Oom.fuse_both _ _ _ _ _ _ q1461 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1463 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.s_eq c)))
                                              have q1464 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.S))
                                              have q1465 := Oom.fuse_left _ _ _ _ _ _ q1294 q1283 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1466 := Oom.fuse_cancel _ _ _ _ _ _ q1465 (Oom.L (Nat.clog 2 (2 ^ c.S)) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1467 := Oom.fuse_both _ _ _ _ _ _ q1466 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1468 := Oom.fuse_neg _ _ _ _ _ _ q1467 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1308
                                              have q1469 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (2 ^ c.S))) (Oom.dot
                                                (Int.ofNat 1) q1283 Oom.dotZ))) :) _ q1464 q1468
                                              have q1470 := Oom.fuse_cancel _ _ _ _ _ _ q1298 (Oom.L (Nat.clog 2 (2 ^ c.S)) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1471 := Oom.fuse_both _ _ _ _ _ _ q1470 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1472 := Oom.fuse_pos _ _ _ _ _ _ q1471 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1469)
                                              have q1473 := Oom.fuse_left _ _ _ _ _ _ q1294 (Oom.L (Nat.clog 2 (2 ^ c.S)) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1474 := Oom.fuse_cancel _ _ _ _ _ _ q1473 (Oom.L (Nat.clog 2 c.s)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1475 := Oom.fuse_both _ _ _ _ _ _ q1474 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1476 := Oom.fuse_neg _ _ _ _ _ _ q1475 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1472
                                              have q1477 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.s)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2
                                                (2 ^ c.S))) Oom.dotZ))) :) _ q1463 q1476
                                              have q1478 := Oom.fuse_cancel _ _ _ _ _ _ q1298 (Oom.L (Nat.clog 2 c.s)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1479 := Oom.fuse_both _ _ _ _ _ _ q1478 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q1480 := Oom.fuse_pos _ _ _ _ _ _ q1479 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1477)
                                              have q1481 := Oom.fuse_pos _ _ _ _ _ _ q1462 rfl rfl rfl true _ q1480 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 104 (shield_eq 104) 7 (@Eq.refl Bool true)))
                                              have q1482 := Oom.fuse_neg _ _ _ _ _ _ q1458 rfl rfl rfl false false q1481
                                              have q1483 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 8)
                                              have q1484 := Oom.fuse_right _ _ _ _ _ _ q1483 q64 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 124999999999999999999999999999999999) rfl
                                              have q1485 := Oom.fuse_cancel _ _ _ _ _ _ q1484 q94 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1486 := Oom.fuse_both _ _ _ _ _ _ q1485 Oom.dotU (Int.negSucc 7) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 7))
                                              have q1487 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 125000000000000000000000000000000000) (Int.ofNat 1)
                                              have q1488 := Oom.fuse_right _ _ _ _ _ _ q1487 q34 (Int.negSucc 999999999999999999) (Int.negSucc 124999999999999999999999999999999999999999999999999999) rfl
                                              have q1489 := Oom.fuse_cancel _ _ _ _ _ _ q1488 q64 (Int.negSucc 124999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1490 := Oom.fuse_both _ _ _ _ _ _ q1489 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q1491 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 125000000000000000000000000000000000000000000000000000) (Int.ofNat 125000000000000000000000000000000000000000000000000000000000000000000001)
                                              have q1492 := Oom.fuse_cancel _ _ _ _ _ _ q1491 q34 (Int.negSucc 124999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1493 := @Eq.refl ℤ (Int.negSucc 125000000000000000000000000000000000000000000000000000000000000000000000)
                                              have q1494 := Oom.fuse_both _ _ _ _ _ _ q1492 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1493
                                              have q1495 := Oom.fuse_pos _ _ _ _ _ _ q1494 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q590
                                              have q1496 := Oom.fuse_pos _ _ _ _ _ _ q1490 rfl rfl rfl true _ q1495 q595
                                              have q1497 := Oom.fuse_pos _ _ _ _ _ _ q1486 rfl rfl rfl true _ q1496 q697
                                              have q1498 := Oom.fuse_cancel _ _ _ _ _ _ q1294 q1451 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1499 := Oom.fuse_both _ _ _ _ _ _ q1498 Oom.dotU (Int.negSucc 0) (Int.ofNat 7) (Int.negSucc 7) rfl
                                              have q1500 := Oom.fuse_neg _ _ _ _ _ _ q1499 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1497
                                              have q1501 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1454 q1482 q1500)
                                              have q1502 := Oom.fuse_cancel _ _ _ _ _ _ q1298 q1451 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1503 := Oom.fuse_both _ _ _ _ _ _ q1502 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
                                              have q1504 := Oom.fuse_pos _ _ _ _ _ _ q1503 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1501
                                              have q1505 := Oom.fuse_left _ _ _ _ _ _ q1294 q1451 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1506 := Oom.fuse_cancel _ _ _ _ _ _ q1505 q1429 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1507 := Oom.fuse_both _ _ _ _ _ _ q1506 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                                              have q1508 := Oom.fuse_neg _ _ _ _ _ _ q1507 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1504
                                              have q1509 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1429 (Oom.dot (Int.ofNat 1) q1451 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1428 _
                                                (@Oom.C.pow _ _)) q1508
                                              let q1511 := Oom.L (Nat.clog 2 f.d + q1428)
                                              let q1512 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q1511 q976)
                                              have q1524 := Oom.fuse_right _ _ _ _ _ _ q58 q18 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1525 := Oom.fuse_right _ _ _ _ _ _ q1524 q94 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                              have q1526 := Oom.fuse_right _ _ _ _ _ _ q1525 q147 (Int.negSucc 103) (Int.negSucc 103) rfl
                                              have q1527 := Oom.fuse_right _ _ _ _ _ _ q1526 q973 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q1528 := Oom.fuse_left _ _ _ _ _ _ q1527 q1406 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1529 := Oom.fuse_cancel _ _ _ _ _ _ q1528 q1511 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1530 := Oom.fuse_both _ _ _ _ _ _ q1529 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) rfl
                                              have q1532 := Oom.fuse_left _ _ _ _ _ _ q1527 q1429 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1533 := Oom.fuse_cancel _ _ _ _ _ _ q1532 q1511 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1534 := Oom.fuse_both _ _ _ _ _ _ q1533 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
                                              have q1537 := fun (q1510 : Oom.Miss true q448 → Oom.Miss true q425 → Oom.Miss true q1090 → Oom.Miss true q1126 → Oom.Miss true q1512 → Oom.Miss true q977 → False) (q1513 : Oom.Miss false
                                                (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1511 (Oom.dot (Int.ofNat 1) q1406 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1511 (Oom.dot
                                                (Int.ofNat 1) q1429 Oom.dotZ))) → False) (q1514 : Oom.Miss true q448) (q1515 : Oom.Miss true q425) (q1516 : Oom.Miss true q1090) (q1517 : Oom.Miss true q1126) (q1518 : Oom.Miss true q977)
                                                (q1519 : Oom.Miss true q1409) (q1520 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q1429 q976))) => have q1522 := (fun (q1521 : Oom.Miss true q1512) =>
                                                q1510 q1514 q1515 q1516 q1517 q1521 q1518 :); have q1536 := (fun (q1523 : Oom.Holds true q1512) => have q1531 := (Oom.fuse_pos _ _ _ _ _ _ q1530 rfl rfl rfl false _ q1519 q1523 :);
                                                have q1535 := (Oom.fuse_pos _ _ _ _ _ _ q1534 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1520 q1523 :); (q1513 q1531 q1535 :) :); (Oom.pivot _ _ q1522 q1536 :)
                                              let q1539 := Oom.L (Nat.clog 2 f.w)
                                              let q1540 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1539 (Oom.dot (Int.ofNat 1) q1511 Oom.dotZ))
                                              let q1542 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q1539 q976)
                                              have q1552 := Oom.fuse_right _ _ _ _ _ _ q1102 q1511 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1553 := Oom.fuse_cancel _ _ _ _ _ _ q1552 q1539 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1554 := Oom.fuse_both _ _ _ _ _ _ q1553 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                                              have q1557 := fun (q1538 : Oom.Miss false q1540 → False)
                                                (q1541 : Oom.Miss true q448 → Oom.Miss true q425 → Oom.Miss true q1090 → Oom.Miss true q1126 → Oom.Miss true q1542 → Oom.Miss true q977 → False) (q1543 : Oom.Miss true q448)
                                                (q1544 : Oom.Miss true q425) (q1545 : Oom.Miss true q1090) (q1546 : Oom.Miss true q1126) (q1547 : Oom.Miss true q1512) (q1548 : Oom.Miss true q977) => have q1550 := (fun
                                                (q1549 : Oom.Miss false q1540) => q1538 q1549 :); have q1556 := (fun (q1551 : Oom.Holds false q1540) => have q1555 := (Oom.fuse_pos _ _ _ _ _ _ q1554 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                (@Eq.refl Bool true) true _ q1547 q1551 :); (q1541 q1543 q1544 q1545 q1546 q1555 q1548 :) :); (Oom.pivot _ _ q1550 q1556 :)
                                              have q1558 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (@Focus.w_eq c f))
                                              have q1559 := Oom.fuse_right _ _ _ _ _ _ q52 q1511 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1560 := Oom.fuse_left _ _ _ _ _ _ q1559 (Oom.L (Nat.clog 2 q640)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1561 := Oom.fuse_cancel _ _ _ _ _ _ q1560 q1539 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1562 := Oom.fuse_both _ _ _ _ _ _ q1561 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1563 := Oom.fuse_cancel _ _ _ _ _ _ q58 q1511 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1564 := Oom.fuse_cancel _ _ _ _ _ _ q1563 (Oom.L (Nat.clog 2 q640)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1565 := Oom.fuse_both _ _ _ _ _ _ q1564 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1566 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q640)) (Oom.dot (Int.ofNat 1) q1511 Oom.dotZ))) (@Oom.Laws.L_leRow _ _
                                                (@Oom.C.mul _ q639))
                                              have q1567 := Oom.fuse_pos _ _ _ _ _ _ q1565 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1566
                                              have q1568 := Oom.fuse_neg _ _ _ _ _ _ q1562 rfl rfl rfl false false q1567
                                              have q1569 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1539 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q640)) Oom.dotZ)))) _
                                                (Oom.Laws.L_leRow _ _ q1558) q1568
                                              let q1571 := Nat.clog 2 q621
                                              let q1572 := Oom.L q1571
                                              let q1573 := Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) q1572 q1123)
                                              have q1586 := fun (q1570 : Oom.Miss false q1573 → False) (q1574 : Oom.Miss true q448 → Oom.Miss true q425 → Oom.Miss true q1090 → Oom.Miss true q1126 → Oom.Miss true q1542 → Oom.Miss true
                                                (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q1572 q976)) → False) (q1575 : Oom.Miss true q448) (q1576 : Oom.Miss true q425) (q1577 : Oom.Miss true q1090)
                                                (q1578 : Oom.Miss true q1126) (q1579 : Oom.Miss true q1542) (q1580 : Oom.Miss true q977) => have q1582 := (fun (q1581 : Oom.Miss false q1573) => q1570 q1581 :); have q1585 := (fun
                                                (q1583 : Oom.Holds false q1573) => q1574 q1575 q1576 q1577 q1578 q1579 (@Oom.fuse_pos _ _ _ _ q1573 q977 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ q976 q1123 _ q1139 q1572 _ _
                                                (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1580 q1583) :); (Oom.pivot _ _ q1582 q1585 :)
                                              let q1588 := Oom.L (Nat.clog 2 c.r0 * shield 1000)
                                              have q1591 := fun (q1587 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1588 (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000)) q1174)))) (q1589 : Oom.Miss false (Oom.dot
                                                (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1588 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1588 _ _ _
                                                (@Oom.Order.step _ _ _ _ _ q1174 rfl) rfl) q1587) q1589
                                              have q1592 := Oom.fuse_left _ _ _ _ _ _ q58 q355 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1593 := Oom.fuse_left _ _ _ _ _ _ q1592 (Oom.L (Nat.clog 2 c.r0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1594 := Oom.fuse_cancel _ _ _ _ _ _ q1593 (Oom.L (shield 1000)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1595 := Oom.fuse_both _ _ _ _ _ _ q1594 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1596 := Oom.fuse_pos _ _ _ _ _ _ q1595 rfl rfl rfl true _ q1169 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1000 (shield_eq 1000) 10 (@Eq.refl Bool true)))
                                              have q1597 := Oom.fuse_left _ _ _ _ _ _ q1170 (Oom.L (shield 1000)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1598 := Oom.fuse_cancel _ _ _ _ _ _ q1597 q1588 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1599 := Oom.fuse_both _ _ _ _ _ _ q1598 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
                                              have q1600 := Oom.fuse_neg _ _ _ _ _ _ q1599 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1596
                                              have q1601 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 129)
                                              have q1602 := Oom.fuse_cancel _ _ _ _ _ _ q1601 q283 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1603 := Oom.fuse_both _ _ _ _ _ _ q1602 Oom.dotU (Int.negSucc 69) (Int.negSucc 58) (Int.negSucc 0) rfl
                                              have q1604 := Oom.fuse_pos _ _ _ _ _ _ q1603 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1336
                                              let q1606 := Oom.L (shield 1000000000000000000 * c.M)
                                              have q1608 := fun (q1605 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q355 (Oom.dot (Int.negSucc 0) q1606 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.R0_lower c)
                                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1606 q355 _ _ rfl) q1605)
                                              have q1609 := Oom.fuse_right _ _ _ _ _ _ q52 q283 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1610 := Oom.fuse_left _ _ _ _ _ _ q1609 q1606 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1611 := Oom.fuse_cancel _ _ _ _ _ _ q1610 q355 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1612 := Oom.fuse_both _ _ _ _ _ _ q1611 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                                              have q1617 := fun (q1613 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1606 (Oom.dot (Int.negSucc 0) q283 (Oom.dot (Int.negSucc 0) (Oom.L
                                                (shield 1000000000000000000)) Oom.dotZ))))) (q1614 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))
                                                (q1615 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q283 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1606 _ _ _
                                                (@Oom.Order.step _ _ _ q283 _ _ rfl) rfl) q1613) q1614 q1615
                                              have q1618 := Oom.fuse_cancel _ _ _ _ _ _ q1327 q283 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1619 := Oom.fuse_cancel _ _ _ _ _ _ q1618 q1606 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1620 := Oom.fuse_both _ _ _ _ _ _ q1619 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                                              have q1621 := Oom.fuse_neg _ _ _ _ _ _ q1620 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1334
                                              have q1622 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 60)
                                              have q1623 := Oom.fuse_cancel _ _ _ _ _ _ q1622 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1624 := Oom.fuse_both _ _ _ _ _ _ q1623 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
                                              have q1625 := Oom.fuse_pos _ _ _ _ _ _ q1624 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1333
                                              let q1626 := Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) q1606 (Oom.dot (Int.negSucc 0) q283 Oom.dotZ))
                                              have q1627 := Oom.FM.Forward.constImp (Oom.Miss false q1626) _ q1625
                                              have q1628 := Oom.fuse_cancel _ _ _ _ _ _ q1622 q283 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1629 := Oom.fuse_both _ _ _ _ _ _ q1628 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
                                              have q1630 := Oom.fuse_pos _ _ _ _ _ _ q1629 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1336
                                              have q1631 := Oom.FM.Forward.constImp (Oom.Miss false q1626) _ q1630
                                              have q1632 := Oom.FM.Forward.lift3 _ _ _ _ q1617 q1621 q1627 q1631
                                              have q1633 := Oom.fuse_cancel _ _ _ _ _ _ q58 q283 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1634 := Oom.fuse_cancel _ _ _ _ _ _ q1633 q1606 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1635 := Oom.fuse_both _ _ _ _ _ _ q1634 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
                                              have q1636 := Oom.fuse_pos _ _ _ _ _ _ q1635 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1632)
                                              have q1637 := Oom.fuse_neg _ _ _ _ _ _ q1612 rfl rfl rfl false false q1636
                                              have q1638 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1608 q1637)
                                              have q1639 := Oom.fuse_right _ _ _ _ _ _ q58 q283 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1640 := Oom.fuse_cancel _ _ _ _ _ _ q1639 q355 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1641 := Oom.fuse_both _ _ _ _ _ _ q1640 Oom.dotU (Int.negSucc 10) (Int.negSucc 58) (Int.negSucc 69) rfl
                                              have q1642 := Oom.fuse_pos _ _ _ _ _ _ q1641 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1604 q1638
                                              have q1643 := Oom.fuse_cancel _ _ _ _ _ _ q1147 q1588 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1644 := Oom.fuse_both _ _ _ _ _ _ q1643 Oom.dotU (Int.negSucc 0) (Int.ofNat 10) (Int.negSucc 10) rfl
                                              have q1645 := Oom.fuse_neg _ _ _ _ _ _ q1644 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1642
                                              have q1646 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1591 q1600 q1645)
                                              have q1647 := Oom.fuse_cancel _ _ _ _ _ _ q1158 q1588 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1648 := Oom.fuse_both _ _ _ _ _ _ q1647 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) rfl
                                              have q1649 := Oom.fuse_pos _ _ _ _ _ _ q1648 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1646
                                              have q1650 := Oom.fuse_left _ _ _ _ _ _ q1147 q1588 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1651 := Oom.fuse_cancel _ _ _ _ _ _ q1650 q1572 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1652 := Oom.fuse_both _ _ _ _ _ _ q1651 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
                                              have q1653 := Oom.fuse_neg _ _ _ _ _ _ q1652 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1649
                                              have q1654 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1572 (Oom.dot (Int.ofNat 1) q1588 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1571 _
                                                (@Oom.C.pow _ _)) q1653
                                              let q1656 := Oom.L (Nat.clog 2 f.w + q1571)
                                              let q1657 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1656 q976)
                                              have q1668 := Oom.fuse_left _ _ _ _ _ _ q1527 q1539 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1669 := Oom.fuse_cancel _ _ _ _ _ _ q1668 q1656 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1670 := Oom.fuse_both _ _ _ _ _ _ q1669 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                                              have q1672 := Oom.fuse_left _ _ _ _ _ _ q1527 q1572 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1673 := Oom.fuse_cancel _ _ _ _ _ _ q1672 q1656 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1674 := Oom.fuse_both _ _ _ _ _ _ q1673 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                                              have q1677 := fun (q1655 : Oom.Miss true q448 → Oom.Miss true q425 → Oom.Miss true q1090 → Oom.Miss true q1126 → Oom.Miss true q1657 → False) (q1658 : Oom.Miss false (Oom.dot
                                                (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1656 (Oom.dot (Int.ofNat 1) q1539 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1656 (Oom.dot
                                                (Int.ofNat 1) q1572 Oom.dotZ))) → False) (q1659 : Oom.Miss true q448) (q1660 : Oom.Miss true q425) (q1661 : Oom.Miss true q1090) (q1662 : Oom.Miss true q1126) (q1663 : Oom.Miss true q1542)
                                                (q1664 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q1572 q976))) => have q1666 := (fun (q1665 : Oom.Miss true q1657) => q1655 q1659 q1660 q1661 q1662 q1665 :);
                                                have q1676 := (fun (q1667 : Oom.Holds true q1657) => have q1671 := (Oom.fuse_pos _ _ _ _ _ _ q1670 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1663 q1667 :);
                                                have q1675 := (Oom.fuse_pos _ _ _ _ _ _ q1674 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1664 q1667 :); (q1658 q1671 q1675 :) :); (Oom.pivot _ _ q1666 q1676 :)
                                              let q1679 := Oom.L (Nat.clog 2 q498)
                                              let q1680 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1679 (Oom.dot (Int.ofNat 1) q1656 Oom.dotZ))
                                              have q1690 := Oom.fuse_right _ _ _ _ _ _ q1102 q1656 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1691 := Oom.fuse_cancel _ _ _ _ _ _ q1690 q1679 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1692 := Oom.fuse_both _ _ _ _ _ _ q1691 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                              have q1695 := fun (q1678 : Oom.Miss false q1680 → False) (q1681 : Oom.Miss true q448 → Oom.Miss true q425 → Oom.Miss true q1090 → Oom.Miss true q1126 → Oom.Miss true (Oom.dot
                                                (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1679 q976)) → False) (q1682 : Oom.Miss true q448) (q1683 : Oom.Miss true q425) (q1684 : Oom.Miss true q1090) (q1685 : Oom.Miss true q1126)
                                                (q1686 : Oom.Miss true q1657) => have q1688 := (fun (q1687 : Oom.Miss false q1680) => q1678 q1687 :); have q1694 := (fun (q1689 : Oom.Holds false q1680) =>
                                                have q1693 := (Oom.fuse_pos _ _ _ _ _ _ q1692 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1686 q1689 :); (q1681 q1682 q1683 q1684 q1685 q1693 :) :);
                                                (Oom.pivot _ _ q1688 q1694 :)
                                              have q1696 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (Nat.card_fin (spool f)))
                                              have q1697 := Oom.fuse_right _ _ _ _ _ _ q52 q1656 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1698 := Oom.fuse_left _ _ _ _ _ _ q1697 (Oom.L (Nat.clog 2 (spool f))) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1699 := Oom.fuse_cancel _ _ _ _ _ _ q1698 q1679 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1700 := Oom.fuse_both _ _ _ _ _ _ q1699 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1701 := Oom.fuse_cancel _ _ _ _ _ _ q58 q1656 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1702 := Oom.fuse_cancel _ _ _ _ _ _ q1701 (Oom.L (Nat.clog 2 q622)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1703 := Oom.fuse_both _ _ _ _ _ _ q1702 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1704 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q622)) (Oom.dot (Int.ofNat 1) q1656 Oom.dotZ))) (@Oom.Laws.L_leRow _ _
                                                (@Oom.C.mul _ q621))
                                              have q1705 := Oom.fuse_pos _ _ _ _ _ _ q1703 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1704
                                              have q1706 := Oom.fuse_left _ _ _ _ _ _ q1697 (Oom.L (Nat.clog 2 q622)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1707 := Oom.fuse_cancel _ _ _ _ _ _ q1706 (Oom.L (Nat.clog 2 (spool f))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1708 := Oom.fuse_both _ _ _ _ _ _ q1707 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1709 := Oom.fuse_neg _ _ _ _ _ _ q1708 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1705
                                              have q1710 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (spool f))) (Oom.dot (Int.ofNat 1) (Oom.L
                                                (Nat.clog 2 q622)) Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.Push.cLog _ q622 (@Oom.eq_le _ q622 (@Eq.refl ℕ q622)))) q1709
                                              have q1711 := Oom.fuse_cancel _ _ _ _ _ _ q1701 (Oom.L (Nat.clog 2 (spool f))) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1712 := Oom.fuse_both _ _ _ _ _ _ q1711 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1713 := Oom.fuse_pos _ _ _ _ _ _ q1712 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1710)
                                              have q1714 := Oom.fuse_neg _ _ _ _ _ _ q1700 rfl rfl rfl false false q1713
                                              have q1715 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1679 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (spool f))) Oom.dotZ)))) _
                                                (Oom.Laws.L_leRow _ _ q1696) q1714
                                              let q1717 := Oom.L (q1121 + Nat.clog 2 q498)
                                              let q1718 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1717 q976)
                                              have q1728 := Oom.fuse_left _ _ _ _ _ _ q1527 q1122 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1729 := Oom.fuse_cancel _ _ _ _ _ _ q1728 q1717 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1730 := Oom.fuse_both _ _ _ _ _ _ q1729 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                              have q1732 := Oom.fuse_left _ _ _ _ _ _ q1527 q1679 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1733 := Oom.fuse_cancel _ _ _ _ _ _ q1732 q1717 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1734 := Oom.fuse_both _ _ _ _ _ _ q1733 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                                              have q1737 := fun (q1716 : Oom.Miss true q448 → Oom.Miss true q425 → Oom.Miss true q1090 → Oom.Miss true q1718 → False) (q1719 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                                                (Int.negSucc 0) q1717 (Oom.dot (Int.ofNat 1) q1122 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1717 (Oom.dot (Int.ofNat 1) q1679 Oom.dotZ))) → False)
                                                (q1720 : Oom.Miss true q448) (q1721 : Oom.Miss true q425) (q1722 : Oom.Miss true q1090) (q1723 : Oom.Miss true q1126) (q1724 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
                                                (Int.ofNat 1) q1679 q976))) => have q1726 := (fun (q1725 : Oom.Miss true q1718) => q1716 q1720 q1721 q1722 q1725 :); have q1736 := (fun (q1727 : Oom.Holds true q1718) =>
                                                have q1731 := (Oom.fuse_pos _ _ _ _ _ _ q1730 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1723 q1727 :); have q1735 := (Oom.fuse_pos _ _ _ _ _ _ q1734
                                                (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1724 q1727 :); (q1719 q1731 q1735 :) :); (Oom.pivot _ _ q1726 q1736 :)
                                              let q1739 := Nat.clog 2 q14
                                              let q1740 := Oom.L q1739
                                              let q1741 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1740 (Oom.dot (Int.ofNat 1) q1717 Oom.dotZ))
                                              have q1750 := Oom.fuse_right _ _ _ _ _ _ q1102 q1717 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1751 := Oom.fuse_cancel _ _ _ _ _ _ q1750 q1740 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1752 := Oom.fuse_both _ _ _ _ _ _ q1751 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                              have q1755 := fun (q1738 : Oom.Miss false q1741 → False) (q1742 : Oom.Miss true q448 → Oom.Miss true q425 → Oom.Miss true q1090 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                                                (Int.ofNat 1) q1740 q976)) → False) (q1743 : Oom.Miss true q448) (q1744 : Oom.Miss true q425) (q1745 : Oom.Miss true q1090) (q1746 : Oom.Miss true q1718) => have q1748 := (fun
                                                (q1747 : Oom.Miss false q1741) => q1738 q1747 :); have q1754 := (fun (q1749 : Oom.Holds false q1741) => have q1753 := (Oom.fuse_pos _ _ _ _ _ _ q1752 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                (@Eq.refl Bool true) true _ q1746 q1749 :); (q1742 q1743 q1744 q1745 q1753 :) :); (Oom.pivot _ _ q1748 q1754 :)
                                              have q1756 := Oom.eq_le _ _ (Nat.card_prod (Fin q4 × q3.Site) (Fin (spool f)))
                                              have q1757 := Oom.fuse_right _ _ _ _ _ _ q52 q1717 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1758 := Oom.fuse_left _ _ _ _ _ _ q1757 (Oom.L (Nat.clog 2 q499)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1759 := Oom.fuse_cancel _ _ _ _ _ _ q1758 q1740 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1760 := Oom.fuse_both _ _ _ _ _ _ q1759 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1761 := Oom.fuse_cancel _ _ _ _ _ _ q58 q1717 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1762 := Oom.fuse_cancel _ _ _ _ _ _ q1761 (Oom.L (Nat.clog 2 q499)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1763 := Oom.fuse_both _ _ _ _ _ _ q1762 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1764 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q499)) (Oom.dot (Int.ofNat 1) q1717 Oom.dotZ))) (@Oom.Laws.L_leRow _ _
                                                (@Oom.C.mul q497 q498))
                                              have q1765 := Oom.fuse_pos _ _ _ _ _ _ q1763 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1764
                                              have q1766 := Oom.fuse_neg _ _ _ _ _ _ q1760 rfl rfl rfl false false q1765
                                              have q1767 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1740 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q499)) Oom.dotZ)))) _
                                                (Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ q1756)) q1766
                                              let q1769 := 1 + width Bool + q1739
                                              let q1770 := Oom.L q1769
                                              let q1771 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1770 q976)
                                              have q1780 := Oom.fuse_left _ _ _ _ _ _ q1527 (Oom.L (1 + width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1781 := Oom.fuse_cancel _ _ _ _ _ _ q1780 q1770 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1782 := Oom.fuse_both _ _ _ _ _ _ q1781 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                              have q1784 := Oom.fuse_left _ _ _ _ _ _ q1527 q1740 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1785 := Oom.fuse_cancel _ _ _ _ _ _ q1784 q1770 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1786 := Oom.fuse_both _ _ _ _ _ _ q1785 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                                              have q1789 := fun (q1768 : Oom.Miss true q448 → Oom.Miss true q1771 → Oom.Miss true q425 → False) (q1772 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1770 (Oom.dot
                                                (Int.ofNat 1) (Oom.L (1 + width Bool)) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1770 (Oom.dot (Int.ofNat 1) q1740 Oom.dotZ))) → False)
                                                (q1773 : Oom.Miss true q448) (q1774 : Oom.Miss true q425) (q1775 : Oom.Miss true q1090) (q1776 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1740 q976))) =>
                                                have q1778 := (fun (q1777 : Oom.Miss true q1771) => q1768 q1773 q1777 q1774 :); have q1788 := (fun (q1779 : Oom.Holds true q1771) => have q1783 := (Oom.fuse_pos _ _ _ _ _ _ q1782
                                                (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1775 q1779 :); have q1787 := (Oom.fuse_pos _ _ _ _ _ _ q1786 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                (@Eq.refl Bool true) false _ q1776 q1779 :); (q1772 q1783 q1787 :) :); (Oom.pivot _ _ q1778 q1788 :)
                                              let q1791 := Oom.L (q972 * q1769)
                                              let q1792 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1791 q424)
                                              have q1800 := Oom.fuse_left _ _ _ _ _ _ q1526 q973 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1801 := Oom.fuse_left _ _ _ _ _ _ q1800 q1770 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1802 := Oom.fuse_cancel _ _ _ _ _ _ q1801 q1791 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1803 := Oom.fuse_both _ _ _ _ _ _ q1802 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q1807 := fun (q1790 : Oom.Miss true q448 → Oom.Miss true q1792 → False) (q1793 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1791 (Oom.dot (Int.ofNat 1) q1770
                                                (Oom.dot (Int.ofNat 1) q973 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1791 Oom.dotZ)) → False) (q1794 : Oom.Miss true q448)
                                                (q1795 : Oom.Miss true q1771) (q1796 : Oom.Miss true q425) => have q1798 := (fun (q1797 : Oom.Miss true q1792) => q1790 q1794 q1797 :); have q1806 := (fun (q1799 : Oom.Holds true q1792) =>
                                                have q1804 := (Oom.fuse_pos _ _ _ _ _ _ q1803 rfl rfl rfl false _ q1795 q1799 :); (q1793 q1804 (@Oom.fuse_pos _ _ _ _ q1792 q425 (@Oom.fuse_both _ _ _ _ _ q424
                                                (@Oom.fuse_cancel _ _ _ _ q424 q424 q1526 q1791 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
                                                (@Eq.refl Bool true) _ _ q1796 q1799) :) :); (Oom.pivot _ _ q1798 q1806 :)
                                              let q1809 := Oom.L q10
                                              let q1810 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1809 (Oom.dot (Int.ofNat 1) q1791 Oom.dotZ))
                                              have q1817 := Oom.fuse_right _ _ _ _ _ _ q1101 q1791 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1818 := Oom.fuse_cancel _ _ _ _ _ _ q1817 q1809 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1819 := Oom.fuse_both _ _ _ _ _ _ q1818 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q1822 := fun (q1808 : Oom.Miss false q1810 → False) (q1811 : Oom.Miss true q448 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1809 q424)) → False)
                                                (q1812 : Oom.Miss true q448) (q1813 : Oom.Miss true q1792) => have q1815 := (fun (q1814 : Oom.Miss false q1810) => q1808 q1814 :); have q1821 := (fun (q1816 : Oom.Holds false q1810) =>
                                                have q1820 := (Oom.fuse_pos _ _ _ _ _ _ q1819 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1813 q1816 :); (q1811 q1812 q1820 :) :); (Oom.pivot _ _ q1815 q1821 :)
                                              let q1824 := Oom.L q11
                                              let q1825 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1824 q424)
                                              have q1831 := Oom.fuse_left _ _ _ _ _ _ q1526 q444 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1832 := Oom.fuse_cancel _ _ _ _ _ _ q1831 q1824 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1833 := Oom.fuse_both _ _ _ _ _ _ q1832 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q1835 := Oom.fuse_left _ _ _ _ _ _ q1526 q1809 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1836 := Oom.fuse_cancel _ _ _ _ _ _ q1835 q1824 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1837 := Oom.fuse_both _ _ _ _ _ _ q1836 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q1841 := fun (q1823 : Oom.Miss true q1825 → False) (q1826 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1824 (Oom.dot
                                                (Int.ofNat 1) q444 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1824 (Oom.dot (Int.ofNat 1) q1809 Oom.dotZ))) → False) (q1827 : Oom.Miss true q448)
                                                (q1828 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1809 q424))) => have q1839 := (fun (q1830 : Oom.Holds true q1825) =>
                                                have q1834 := (Oom.fuse_pos _ _ _ _ _ _ q1833 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1827 q1830 :); have q1838 := (Oom.fuse_pos _ _ _ _ _ _ q1837
                                                (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1828 q1830 :); (q1826 q1834 q1838 :) :); (Oom.pivot _ _ (fun (q1829 : Oom.Miss true q1825) => q1823 q1829) q1839 :)
                                              let q1843 := Oom.L q16
                                              let q1844 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1843 (Oom.dot (Int.ofNat 1) q1824 Oom.dotZ))
                                              have q1850 := Oom.fuse_right _ _ _ _ _ _ q1101 q1824 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1851 := Oom.fuse_cancel _ _ _ _ _ _ q1850 q1843 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1852 := Oom.fuse_both _ _ _ _ _ _ q1851 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1855 := fun (q1842 : Oom.Miss false q1844 → False) (q1845 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1843 q424)) → False) (q1846 : Oom.Miss true q1825) =>
                                                have q1848 := (fun (q1847 : Oom.Miss false q1844) => q1842 q1847 :); have q1854 := (fun (q1849 : Oom.Holds false q1844) => have q1853 := (Oom.fuse_pos _ _ _ _ _ _ q1852 (@Eq.refl Bool true)
                                                (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1846 q1849 :); (q1845 q1853 :) :); (Oom.pivot _ _ q1848 q1854 :)
                                              have q1856 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q16))
                                              let q1857 := peak fun (i : Fin (count c)) => tally fun (i_1 : Fin f.w) => if h : (DFunLike.coe finProdFinEquiv (i, i_1)).val < q14 then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)
                                              have q1858 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card (Fin (count c)) * q1857))
                                              have q1872 := fun (q1859 : Fin (count c)) => have q1867 := (fun (q1860 : Fin f.w) => have q1862 := (fun (q1861 : PLift ((DFunLike.coe finProdFinEquiv (q1859, q1860)).val < q14)) =>
                                                Nat.le_refl 0 :); have q1864 := (fun (q1863 : PLift ¬(DFunLike.coe finProdFinEquiv (q1859, q1860)).val < q14) => Nat.le_refl 0 :); have q1865 := (Oom.Push.maxi _ _ _ _ (peak_le q1862)
                                                (peak_le q1864) :); have q1866 := (@dite_up ((DFunLike.coe finProdFinEquiv (q1859, q1860)).val < q14) (Nat.decLt (DFunLike.coe finProdFinEquiv (q1859, q1860)).val q14) (fun h => 0) (fun h =>
                                                0) :); (Nat.le_trans q1866 q1865 :) :); have q1868 := (Oom.Push.mul _ _ _ _ (Nat.le_refl (Nat.card (Fin f.w))) (peak_le q1867) :); have q1869 := (@Oom.sum_bound (Fin f.w) (Fintype.ofFinite
                                                (Fin f.w)) (fun i => if h : (DFunLike.coe finProdFinEquiv (q1859, i)).val < q14 then 0 else 0) :); have q1870 := (@Eq.refl ℕ (@Finset.sum (Fin f.w) ℕ _ (@Finset.univ (Fin f.w)
                                                (Fintype.ofFinite (Fin f.w))) (fun i => if h : (DFunLike.coe finProdFinEquiv (q1859, i)).val < q14 then 0 else 0)) :); have q1871 := (Oom.eq_le (tally fun (i : Fin f.w) =>
                                                if h : (DFunLike.coe finProdFinEquiv (q1859, i)).val < q14 then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)) _ q1870 :); (Nat.le_trans q1871 (Nat.le_trans q1869 q1868) :)
                                              have q1873 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card (Fin f.w) * max 0 0))
                                              have q1874 := Oom.fuse_cancel _ _ _ _ _ _ q898 (Oom.L (max 0 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1875 := Oom.fuse_both _ _ _ _ _ _ q1874 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1876 := Oom.fuse_neg _ _ _ _ _ _ q1875 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q903
                                              have q1877 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (max 0 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) (Oom.Miss false
                                                (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (max 0 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ (max 0 0))) q1876 q1876
                                              have q1878 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.L (max 0 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1879 := Oom.fuse_both _ _ _ _ _ _ q1878 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1880 := Oom.fuse_pos _ _ _ _ _ _ q1879 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1877)
                                              let q1881 := Oom.L (Nat.card (Fin f.w) * max 0 0)
                                              let q1882 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1881 Oom.dotZ)
                                              have q1883 := Oom.FM.Forward.constImp (Oom.Miss false q1882) _ q1880
                                              have q1884 := Oom.FM.Forward.lift2 (Oom.Miss false q1882) _ _ (And.right (And.right q1873)) (@Oom.FM.Forward.trivialImp _) q1883
                                              have q1885 := Oom.fuse_cancel _ _ _ _ _ _ q58 q1881 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1886 := Oom.fuse_both _ _ _ _ _ _ q1885 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                              have q1887 := Oom.fuse_pos _ _ _ _ _ _ q1886 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1884)
                                              have q1888 := Oom.fuse_left _ _ _ _ _ _ q52 q1881 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1889 := Oom.fuse_cancel _ _ _ _ _ _ q1888 (Oom.L q1857) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1890 := Oom.fuse_both _ _ _ _ _ _ q1889 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q1891 := Oom.fuse_neg _ _ _ _ _ _ q1890 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1887
                                              have q1892 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1857) (Oom.dot (Int.ofNat 1) q1881 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                                (peak_le q1872)) q1891
                                              have q1893 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.L q1857) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1894 := Oom.fuse_both _ _ _ _ _ _ q1893 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q1895 := Oom.fuse_pos _ _ _ _ _ _ q1894 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1892)
                                              let q1896 := Oom.L (Nat.card (Fin (count c)) * q1857)
                                              let q1897 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1896 Oom.dotZ)
                                              have q1898 := Oom.FM.Forward.constImp (Oom.Miss false q1897) _ q1895
                                              have q1899 := Oom.FM.Forward.lift2 (Oom.Miss false q1897) _ _ (And.right (And.right q1858)) (@Oom.FM.Forward.trivialImp _) q1898
                                              have q1900 := Oom.fuse_cancel _ _ _ _ _ _ q58 q1896 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1901 := Oom.fuse_both _ _ _ _ _ _ q1900 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                              have q1902 := Oom.fuse_pos _ _ _ _ _ _ q1901 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1899)
                                              have q1903 := Oom.fuse_left _ _ _ _ _ _ q52 q1896 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              let q1904 := @Oom.L (@Finset.sum (Fin (count c)) ℕ _ (@Finset.univ (Fin (count c)) (Fintype.ofFinite (Fin (count c)))) (fun (i : Fin (count c)) => tally fun (i_1 : Fin f.w) =>
                                                if h : (DFunLike.coe finProdFinEquiv (i, i_1)).val < q14 then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)))
                                              have q1905 := Oom.fuse_cancel _ _ _ _ _ _ q1903 q1904 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1906 := Oom.fuse_both _ _ _ _ _ _ q1905 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q1907 := Oom.fuse_neg _ _ _ _ _ _ q1906 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1902
                                              have q1908 := @Oom.sum_bound (Fin (count c)) (Fintype.ofFinite (Fin (count c))) (fun (i : Fin (count c)) => tally fun (i_1 : Fin f.w) => if h : (DFunLike.coe finProdFinEquiv
                                                (i, i_1)).val < q14 then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0))
                                              have q1909 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1904 (Oom.dot (Int.ofNat 1) q1896 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1908) q1907
                                              have q1910 := Oom.fuse_cancel _ _ _ _ _ _ q58 q1904 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1911 := Oom.fuse_both _ _ _ _ _ _ q1910 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                                              have q1912 := Oom.fuse_pos _ _ _ _ _ _ q1911 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1909)
                                              have q1913 := Oom.fuse_left _ _ _ _ _ _ q52 q1904 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1914 := Oom.fuse_cancel _ _ _ _ _ _ q1913 (Oom.L q15) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1915 := Oom.fuse_both _ _ _ _ _ _ q1914 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                              have q1916 := Oom.fuse_neg _ _ _ _ _ _ q1915 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1912
                                              have q1917 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q15) (Oom.dot (Int.ofNat 1) q1904 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q15 _
                                                (@Oom.eq_le q15 _ rfl)) q1916
                                              have q1918 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.L q15) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1919 := Oom.fuse_both _ _ _ _ _ _ q1918 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q1920 := Oom.fuse_pos _ _ _ _ _ _ q1919 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1917)
                                              have q1921 := Oom.FM.Forward.constImp (Oom.Miss false q1844) _ q1920
                                              have q1922 := Oom.FM.Forward.lift2 (Oom.Miss false q1844) _ _ (And.left q1856) (@Oom.FM.Forward.trivialImp _) q1921
                                              let q1924 := Oom.L q2
                                              have q1927 := Oom.fuse_right _ _ _ _ _ _ q52 q18 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1928 := Oom.fuse_right _ _ _ _ _ _ q1927 q94 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                                              have q1929 := Oom.fuse_right _ _ _ _ _ _ q1928 q147 (Int.negSucc 103) (Int.ofNat 104) rfl
                                              have q1930 := Oom.fuse_left _ _ _ _ _ _ q1929 q1924 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q1931 := Oom.fuse_cancel _ _ _ _ _ _ q1930 q1843 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1932 := Oom.fuse_both _ _ _ _ _ _ q1931 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q1933 := Oom.fuse_cancel _ _ _ _ _ _ q58 q18 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q1934 := Oom.fuse_cancel _ _ _ _ _ _ q1933 q94 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                              have q1935 := Oom.fuse_cancel _ _ _ _ _ _ q1934 q147 (Int.ofNat 104) (Int.negSucc 103) rfl
                                              have q1936 := Oom.fuse_cancel _ _ _ _ _ _ q1935 q1924 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1937 := Oom.fuse_both _ _ _ _ _ _ q1936 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              let q1939 := Oom.L (c.S ^ shield 10000)
                                              have q1943 := fun (q1938 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1924 (Oom.dot (Int.negSucc 0) q1939 (Oom.dot (Int.negSucc 0) q625 Oom.dotZ)))))
                                                (q1940 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q625 Oom.dotZ))) (q1941 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                                                (Int.negSucc 0) q1939 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1924 _ _ _ (@Oom.Order.step _ _ q625 q1939 _ _ rfl) rfl) q1938) q1940 q1941
                                              have q1944 := Oom.fuse_left _ _ _ _ _ _ q1929 q625 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1945 := Oom.fuse_left _ _ _ _ _ _ q1944 q1939 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q1946 := Oom.fuse_cancel _ _ _ _ _ _ q1945 q1924 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1947 := Oom.fuse_both _ _ _ _ _ _ q1946 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1948 := Oom.fuse_cancel _ _ _ _ _ _ q153 q94 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                                              have q1949 := Oom.fuse_left _ _ _ _ _ _ q1948 q147 (Int.ofNat 104) (Int.ofNat 104) rfl
                                              have q1950 := Oom.fuse_left _ _ _ _ _ _ q1949 q625 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q1951 := Oom.fuse_cancel _ _ _ _ _ _ q1950 q1939 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1952 := Oom.fuse_both _ _ _ _ _ _ q1951 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q1955 := fun (q1953 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q625 q648))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.w_eq c f)))
                                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q641 q625 _ q648 rfl) q1953)
                                              have q1956 := Oom.fuse_right _ _ _ _ _ _ q1927 q147 (Int.negSucc 103) (Int.ofNat 104) rfl
                                              have q1957 := Oom.fuse_left _ _ _ _ _ _ q1956 q641 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1958 := Oom.fuse_cancel _ _ _ _ _ _ q1957 q625 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1959 := Oom.fuse_both _ _ _ _ _ _ q1958 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1964 := fun (q1960 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q641 (Oom.dot (Int.negSucc 0) q646 (Oom.dot (Int.negSucc 0) q204 Oom.dotZ)))))
                                                (q1961 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q204 Oom.dotZ))) (q1962 : Oom.Miss false q708) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
                                                (@Oom.Order.ins _ q641 _ _ _ (@Oom.Order.step _ _ q204 q646 _ _ rfl) rfl) q1960) q1961 q1962
                                              have q1965 := Oom.fuse_left _ _ _ _ _ _ q1956 q204 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1966 := Oom.fuse_left _ _ _ _ _ _ q1965 q646 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q1967 := Oom.fuse_cancel _ _ _ _ _ _ q1966 q641 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1968 := Oom.fuse_both _ _ _ _ _ _ q1967 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1969 := Oom.fuse_cancel _ _ _ _ _ _ q153 q147 (Int.ofNat 104) (Int.negSucc 103) rfl
                                              have q1970 := Oom.fuse_left _ _ _ _ _ _ q1969 q204 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1971 := Oom.fuse_cancel _ _ _ _ _ _ q1970 q646 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1972 := Oom.fuse_both _ _ _ _ _ _ q1971 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1974 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.binary c f))
                                              have q1976 := fun (q1973 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q204 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ f.bits)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ q1974
                                                (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q204 _ _ rfl) q1973)
                                              have q1977 := Oom.fuse_left _ _ _ _ _ _ q1927 (Oom.L (2 ^ f.bits) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q1978 := Oom.fuse_cancel _ _ _ _ _ _ q1977 q204 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1979 := Oom.fuse_both _ _ _ _ _ _ q1978 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1980 := Oom.fuse_cancel _ _ _ _ _ _ q1933 (Oom.L (2 ^ f.bits) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1981 := Oom.fuse_both _ _ _ _ _ _ q1980 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q1982 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ f.bits :))
                                              have q1983 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ f.bits)) q22) :) q1982
                                              have q1984 := Oom.fuse_pos _ _ _ _ _ _ q1981 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1983
                                              have q1985 := Oom.fuse_neg _ _ _ _ _ _ q1979 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1984
                                              have q1986 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1976 q1985)
                                              have q1987 := Oom.fuse_cancel _ _ _ _ _ _ q1933 q204 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q1988 := Oom.fuse_both _ _ _ _ _ _ q1987 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q1989 := Oom.fuse_pos _ _ _ _ _ _ q1988 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1986
                                              have q1990 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q639) _ (shield_eq 104) (@Eq.refl Bool true)
                                              have q1991 := Oom.fuse_right _ _ _ _ _ _ q660 q147 (Int.negSucc 103) (Int.ofNat 1) rfl
                                              have q1992 := Oom.fuse_left _ _ _ _ _ _ q1991 q175 (Int.negSucc 103) (Int.negSucc 0) rfl
                                              have q1993 := Oom.fuse_cancel _ _ _ _ _ _ q1992 q646 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q1994 := Oom.fuse_both _ _ _ _ _ _ q1993 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q1995 := Oom.fuse_neg _ _ _ _ _ _ q1994 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ q176 _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q196 q175 _ _ (@Eq.refl ℤ
                                                (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ q176
                                                (Oom.FM.Forward.lift1 _ _ q191 q202)))
                                              have q1996 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q646 (Oom.dot (Int.negSucc 103) q175 Oom.dotZ)))) _ q1990 q1995
                                              have q1997 := Oom.fuse_pos _ _ _ _ _ _ q1972 rfl rfl rfl true _ q1989 (Oom.FM.Forward.toHolds _ _ q1996)
                                              have q1998 := Oom.fuse_neg _ _ _ _ _ _ q1968 rfl rfl rfl false false q1997
                                              let q1999 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q641 (Oom.dot (Int.negSucc 103) q147 q22))
                                              have q2000 := Oom.fuse_cancel _ _ _ _ _ _ q1524 q204 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q2001 := Oom.fuse_both _ _ _ _ _ _ q2000 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                              have q2002 := Oom.fuse_both _ _ _ _ _ _ q225 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                              have q2003 := Oom.fuse_pos _ _ _ _ _ _ q2002 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q727
                                              have q2004 := Oom.fuse_pos _ _ _ _ _ _ q2001 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2003 q1986
                                              have q2005 := Oom.FM.Forward.constImp (Oom.Miss false q1999) _ q2004
                                              have q2006 := Oom.fuse_pos _ _ _ _ _ _ q694 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q590
                                              have q2007 := Oom.fuse_pos _ _ _ _ _ _ q690 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2006 q595
                                              have q2008 := Oom.fuse_pos _ _ _ _ _ _ q685 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2007 q697
                                              have q2009 := Oom.fuse_pos _ _ _ _ _ _ q702 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2008 q699
                                              have q2010 := Oom.fuse_right _ _ _ _ _ _ q58 q147 (Int.negSucc 103) (Int.negSucc 103) rfl
                                              have q2011 := Oom.fuse_cancel _ _ _ _ _ _ q2010 q646 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q2012 := Oom.fuse_both _ _ _ _ _ _ q2011 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                              have q2013 := Oom.fuse_pos _ _ _ _ _ _ q2012 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2009 (Oom.FM.Forward.toHolds _ _ q1996)
                                              have q2014 := Oom.FM.Forward.constImp (Oom.Miss false q1999) _ q2013
                                              have q2015 := Oom.FM.Forward.lift3 _ _ _ _ q1964 q1998 q2005 q2014
                                              have q2016 := Oom.fuse_cancel _ _ _ _ _ _ q1933 q147 (Int.ofNat 104) (Int.negSucc 103) rfl
                                              have q2017 := Oom.fuse_cancel _ _ _ _ _ _ q2016 q641 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q2018 := Oom.fuse_both _ _ _ _ _ _ q2017 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q2019 := Oom.fuse_pos _ _ _ _ _ _ q2018 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2015)
                                              have q2020 := Oom.fuse_neg _ _ _ _ _ _ q1959 rfl rfl rfl false false q2019
                                              have q2021 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1955 q2020)
                                              have q2022 := Oom.fuse_cancel _ _ _ _ _ _ q2016 q625 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q2023 := Oom.fuse_both _ _ _ _ _ _ q2022 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q2024 := Oom.fuse_pos _ _ _ _ _ _ q2023 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2021
                                              have q2025 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.S ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                                              have q2026 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                                              have q2027 := Oom.fuse_right _ _ _ _ _ _ q2026 q94 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                              have q2028 := Oom.fuse_left _ _ _ _ _ _ q2027 q1283 (Int.negSucc 9999) (Int.negSucc 0) rfl
                                              have q2029 := Oom.fuse_cancel _ _ _ _ _ _ q2028 q1939 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q2030 := Oom.fuse_both _ _ _ _ _ _ q2029 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q2033 := fun (q2031 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1283 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dS)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _
                                                (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.S_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q1283 _ _ rfl) q2031)
                                              have q2034 := Oom.fuse_right _ _ _ _ _ _ q52 q94 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q2035 := Oom.fuse_left _ _ _ _ _ _ q2034 (Oom.L (2 ^ c.dS) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q2036 := Oom.fuse_cancel _ _ _ _ _ _ q2035 q1283 (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q2037 := Oom.fuse_both _ _ _ _ _ _ q2036 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q2038 := Oom.fuse_cancel _ _ _ _ _ _ q58 q94 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q2039 := Oom.fuse_cancel _ _ _ _ _ _ q2038 (Oom.L (2 ^ c.dS) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q2040 := Oom.fuse_both _ _ _ _ _ _ q2039 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q2041 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dS :))
                                              have q2042 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dS)) (Oom.dot (Int.negSucc 0) q94 Oom.dotZ)) :) q2041
                                              have q2043 := Oom.fuse_pos _ _ _ _ _ _ q2040 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2042
                                              have q2044 := Oom.fuse_neg _ _ _ _ _ _ q2037 rfl rfl rfl false false q2043
                                              have q2045 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2033 q2044)
                                              have q2046 := Oom.fuse_cancel _ _ _ _ _ _ q2038 q1283 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q2047 := Oom.fuse_both _ _ _ _ _ _ q2046 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q2048 := Oom.fuse_pos _ _ _ _ _ _ q2047 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2045
                                              have q2049 := Oom.fuse_neg _ _ _ _ _ _ q2030 rfl rfl rfl false false q2048
                                              have q2050 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1939 (Oom.dot (Int.negSucc 9999) q1283 Oom.dotZ)))) _ q2025 q2049
                                              have q2051 := Oom.fuse_pos _ _ _ _ _ _ q1952 rfl rfl rfl true _ q2024 (Oom.FM.Forward.toHolds _ _ q2050)
                                              have q2052 := Oom.fuse_neg _ _ _ _ _ _ q1947 rfl rfl rfl false false q2051
                                              have q2053 := Oom.fuse_pos _ _ _ _ _ _ q726 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q727
                                              have q2054 := Oom.fuse_pos _ _ _ _ _ _ q723 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2053 q590
                                              have q2055 := Oom.fuse_pos _ _ _ _ _ _ q719 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2054 q595
                                              have q2056 := Oom.fuse_pos _ _ _ _ _ _ q715 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2055 q697
                                              have q2057 := Oom.fuse_pos _ _ _ _ _ _ q734 rfl rfl rfl false _ q2056 q699
                                              have q2058 := Oom.fuse_right _ _ _ _ _ _ q1524 q147 (Int.negSucc 103) (Int.negSucc 103) rfl
                                              have q2059 := Oom.fuse_cancel _ _ _ _ _ _ q2058 q625 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q2060 := Oom.fuse_both _ _ _ _ _ _ q2059 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q2061 := Oom.fuse_pos _ _ _ _ _ _ q2060 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2057 q2021
                                              let q2062 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1924 q424)
                                              have q2063 := Oom.FM.Forward.constImp (Oom.Miss false q2062) _ q2061
                                              have q2064 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000) (Int.ofNat 1)
                                              have q2065 := Oom.fuse_right _ _ _ _ _ _ q2064 q34 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) rfl
                                              have q2066 := Oom.fuse_cancel _ _ _ _ _ _ q2065 q64 (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q2067 := Oom.fuse_both _ _ _ _ _ _ q2066 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q2068 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000)
                                                (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000001)
                                              have q2069 := Oom.fuse_cancel _ _ _ _ _ _ q2068 q34 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q2070 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000)
                                              have q2071 := Oom.fuse_both _ _ _ _ _ _ q2069 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2070
                                              have q2072 := Oom.fuse_pos _ _ _ _ _ _ q2071 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q590
                                              have q2073 := Oom.fuse_pos _ _ _ _ _ _ q2067 rfl rfl rfl false _ q2072 q595
                                              have q2074 := Oom.fuse_right _ _ _ _ _ _ q388 q64 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999) rfl
                                              have q2075 := Oom.fuse_cancel _ _ _ _ _ _ q2074 q94 (Int.negSucc 9999) (Int.ofNat 1) rfl
                                              have q2076 := Oom.fuse_both _ _ _ _ _ _ q2075 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                              have q2077 := Oom.fuse_pos _ _ _ _ _ _ q2076 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2073 q697
                                              have q2078 := Oom.fuse_right _ _ _ _ _ _ q58 q94 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                                              have q2079 := Oom.fuse_cancel _ _ _ _ _ _ q2078 q1939 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q2080 := Oom.fuse_both _ _ _ _ _ _ q2079 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                              have q2081 := Oom.fuse_pos _ _ _ _ _ _ q2080 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2077 (Oom.FM.Forward.toHolds _ _ q2050)
                                              have q2082 := Oom.FM.Forward.constImp (Oom.Miss false q2062) _ q2081
                                              have q2083 := Oom.FM.Forward.lift3 _ _ _ _ q1943 q2052 q2063 q2082
                                              have q2084 := Oom.fuse_pos _ _ _ _ _ _ q1937 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2083)
                                              have q2085 := Oom.fuse_neg _ _ _ _ _ _ q1932 rfl rfl rfl true true q2084
                                              have q2087 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q11))
                                              have q2092 := fun (q2089 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1791 (Oom.dot (Int.ofNat 1) q1770 (Oom.dot (Int.ofNat 1) q973 Oom.dotZ)))))
                                                (q2090 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1791 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q972 q1769 _ rfl) (@Oom.Order.restore _ _ _ _
                                                (@Oom.Order.ins _ q1791 _ _ _ (@Oom.Order.step _ _ q973 q1770 _ _ rfl) rfl) q2089) q2090
                                              have q2093 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1769))
                                              have q2095 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1121 + Nat.clog 2 q498))
                                              have q2097 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 f.w + q1571))
                                              have q2100 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 f.d + q1428))
                                              have q2107 := Oom.fuse_cancel _ _ _ _ _ _ q548 q355 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q2108 := Oom.fuse_both _ _ _ _ _ _ q2107 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q2109 := Oom.fuse_neg _ _ _ _ _ _ q2108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q547
                                              have q2110 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q355 q552))) _ (Oom.Laws.L_leRow _ _ (Scale.R0_upper c)) q2109
                                              have q2112 := Oom.fuse_right _ _ _ _ _ _ q52 q34 (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q2113 := Oom.fuse_left _ _ _ _ _ _ q2112 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                              have q2114 := Oom.fuse_cancel _ _ _ _ _ _ q2113 q283 (Int.negSucc 0) (Int.negSucc 0) rfl
                                              have q2115 := Oom.fuse_both _ _ _ _ _ _ q2114 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                              have q2116 := Oom.fuse_cancel _ _ _ _ _ _ q58 q34 (Int.negSucc 0) (Int.ofNat 1) rfl
                                              have q2117 := Oom.fuse_cancel _ _ _ _ _ _ q2116 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                              have q2118 := Oom.fuse_both _ _ _ _ _ _ q2117 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                              have q2119 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M :))
                                              have q2120 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.M)) (Oom.dot (Int.ofNat 1) q34 Oom.dotZ)) :) q2119
                                              have q2121 := Oom.fuse_pos _ _ _ _ _ _ q2118 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2120
                                              have q2122 := Oom.fuse_neg _ _ _ _ _ _ q2115 rfl rfl rfl false false q2121
                                              have q2123 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q283 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.M)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _
                                                (Scale.M_upper c)) q2122
                                              have q2125 := fun (q1 : Nat.lt q2 q16) => have q1926 := (fun (q1923 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1843 (Oom.dot (Int.negSucc 0) q1924 Oom.dotZ)))) =>
                                                And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1924 q1843 _ _ rfl) q1923) :); have q2086 := (Oom.combine _ _ _ q1855 q1922
                                                (Oom.FM.Forward.lift1 _ _ q1926 q2085) :); have q2088 := (Oom.combine _ _ _ q1822 (@Oom.Laws.L_leRow q10 _ (@Oom.eq_le q10 _ rfl)) (Oom.combine _ _ _ q1841 q2086 q2087) :);
                                                have q2094 := (Oom.combine _ _ _ q1789 (Oom.combine _ _ _ q1807 q2088 q2092) q2093 :); have q2096 := (Oom.combine _ _ _ q1737 (Oom.combine _ _ _ q1755 q1767 q2094) (And.left q2095) :);
                                                have q2098 := (Oom.combine _ _ _ q1677 (Oom.combine _ _ _ q1695 q1715 q2096) (And.left q2097) :); have q2099 := (Oom.combine _ _ _ q1557 q1569 (Oom.combine _ _ _ q1586 q1654 q2098) :);
                                                have q2101 := (Oom.combine _ _ _ q1449 q1509 (Oom.combine _ _ _ q1537 q2099 (And.left q2100)) :); have q2102 := (Oom.combine _ _ _ q1251 q1404 (Oom.combine _ _ _ q1425 q1426 q2101) :);
                                                have q2103 := (Oom.combine _ _ _ q1107 q1119 (Oom.combine _ _ _ q1145 q1228 q2102) :); have q2104 := (Oom.combine _ _ _ q1019 (Oom.FM.Forward.lift2 _ _ _ q1024 q1071 q1087) q2103 :);
                                                have q2105 := (Oom.combine _ _ _ q442 (Oom.FM.Forward.lift1 _ _ q163 q173) (Oom.combine _ _ _ q465 q969 q2104) :); have q2106 := (Oom.combine _ _ _ q421
                                                (Oom.FM.Forward.lift1 _ _ q112 q145) q2105 :); have q2111 := (Oom.combine _ _ _ q353 (Oom.FM.Forward.lift1 _ _ q82 q92) (Oom.combine _ _ _ q372 q2106 q2110) :);
                                                have q2124 := (Oom.combine _ _ _ q281 (Oom.FM.Forward.lift1 _ _ q51 q62) (Oom.combine _ _ _ q300 q2111 q2123) :); (Oom.combine _ _ _ q32 q237 q2124 :)
                                              exact Nat.le_of_not_gt q2125)

lemma chunks_off (x : g.Packet f) (j : Batch c) (h : ¬ active (pop x.1) f.w j) :
    g.chunks f x j = fun _ => false := by
  funext b
  simp only [chunks, pack]
  split
  · rw [masked, if_neg]
    rw [compact_symm x.1]
    exact fun lt => h (lt_of_le_of_lt (Nat.le_add_left ..) lt)
  · rfl

set_option maxHeartbeats 4000000 in
lemma chunks_eq (x y : g.Packet f) (h : x.1 = y.1) :
    (∀ j, g.chunks f x j = g.chunks f y j) ↔ g.Agree f x y := by
  rcases x with ⟨m, a⟩
  rcases y with ⟨m', b⟩
  dsimp at h; subst m'
  constructor
  · intro e i p
    let q := compact m i
    have le : Nat.card (g.Bit f) ≤ count c * f.w := by (set_option backward.isDefEq.respectTransparency false in
                                                        let qq2 := count c
                                                        let qq3 := g.toBase
                                                        let qq4 := qq3.F.m
                                                        let qq5 := Nat.card ((Fin qq4 × qq3.F.Site) × Fin (spool f))
                                                        have qq6 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                                        have qq7 := Oom.fuse_right _ _ _ _ _ _ qq6 (Oom.V f.bits) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        let qq8 := Oom.V c.R0
                                                        have qq9 := Oom.fuse_right _ _ _ _ _ _ qq7 qq8 (Int.ofNat 1002) (Int.negSucc 1001) rfl
                                                        let qq10 := Oom.V c.S
                                                        have qq11 := Oom.fuse_right _ _ _ _ _ _ qq9 qq10 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                        let qq12 := Nat.card (Fin qq4 × qq3.F.Site)
                                                        let qq13 := Oom.L (qq12 * Nat.card (Fin (spool f)))
                                                        have qq14 := Oom.fuse_left _ _ _ _ _ _ qq11 qq13 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        let qq15 := Oom.L qq5
                                                        have qq16 := Oom.fuse_cancel _ _ _ _ _ _ qq14 qq15 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq17 := Oom.fuse_both _ _ _ _ _ _ qq16 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq18 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                                        have qq19 := Oom.fuse_cancel _ _ _ _ _ _ qq18 (Oom.V f.bits) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq20 := Oom.fuse_cancel _ _ _ _ _ _ qq19 qq8 (Int.negSucc 1001) (Int.ofNat 1002) rfl
                                                        have qq21 := Oom.fuse_cancel _ _ _ _ _ _ qq20 qq10 (Int.negSucc 103) (Int.ofNat 104) rfl
                                                        have qq22 := Oom.fuse_cancel _ _ _ _ _ _ qq21 qq13 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have qq23 := Oom.fuse_both _ _ _ _ _ _ qq22 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        let qq25 := Oom.L (Nat.card (Fin (spool f)))
                                                        let qq26 := Oom.L qq12
                                                        have qq29 := fun (qq24 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq13 (Oom.dot (Int.ofNat 1) qq25 (Oom.dot (Int.ofNat 1) qq26 Oom.dotZ)))))
                                                          (qq27 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq13 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up qq12 _ _ rfl) (@Oom.Order.restore _ _ _ _
                                                          (@Oom.Order.ins _ qq13 _ _ _ (@Oom.Order.step _ _ qq26 qq25 _ _ rfl) rfl) qq24) qq27
                                                        have qq30 := Oom.fuse_left _ _ _ _ _ _ qq11 qq26 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq31 := Oom.fuse_left _ _ _ _ _ _ qq30 qq25 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                        have qq32 := Oom.fuse_cancel _ _ _ _ _ _ qq31 qq13 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq33 := Oom.fuse_both _ _ _ _ _ _ qq32 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq34 := Oom.fuse_both _ _ _ _ _ _ qq19 qq8 (Int.negSucc 1001) (Int.ofNat 1000) (Int.negSucc 1) rfl
                                                        have qq35 := Oom.fuse_cancel _ _ _ _ _ _ qq34 qq10 (Int.negSucc 103) (Int.ofNat 104) rfl
                                                        have qq36 := Oom.fuse_left _ _ _ _ _ _ qq35 qq26 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                        have qq37 := Oom.fuse_cancel _ _ _ _ _ _ qq36 qq25 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq38 := Oom.fuse_both _ _ _ _ _ _ qq37 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq39 := Oom.fuse_right _ _ _ _ _ _ qq6 qq8 (Int.ofNat 2) (Int.negSucc 1) rfl
                                                        let qq40 := Nat.card (Fin qq4)
                                                        let qq41 := Nat.card qq3.F.Site
                                                        let qq42 := Oom.L (qq40 * qq41)
                                                        have qq43 := Oom.fuse_left _ _ _ _ _ _ qq39 qq42 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq44 := Oom.fuse_cancel _ _ _ _ _ _ qq43 qq26 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq45 := Oom.fuse_both _ _ _ _ _ _ qq44 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq49 := fun (qq46 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq42 (Oom.dot (Int.ofNat 1) (Oom.L qq41) (Oom.dot (Int.ofNat 1)
                                                          (Oom.L qq40) Oom.dotZ))))) (qq47 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq42 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up qq40 qq41 _ rfl)
                                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ qq42 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) qq46) qq47
                                                        have qq50 := Oom.fuse_left _ _ _ _ _ _ qq39 (Oom.L qq40) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq51 := Oom.fuse_left _ _ _ _ _ _ qq50 (Oom.L qq41) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq52 := Oom.fuse_cancel _ _ _ _ _ _ qq51 qq42 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq53 := Oom.fuse_both _ _ _ _ _ _ qq52 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq54 := Oom.fuse_both _ _ _ _ _ _ qq18 qq8 (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have qq55 := Oom.fuse_left _ _ _ _ _ _ qq54 (Oom.L qq40) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq56 := Oom.fuse_cancel _ _ _ _ _ _ qq55 (Oom.L qq41) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have qq57 := Oom.fuse_both _ _ _ _ _ _ qq56 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq58 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin qq4))
                                                        have qq59 := Oom.fuse_right _ _ _ _ _ _ qq6 qq8 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have qq60 := Oom.fuse_left _ _ _ _ _ _ qq59 (Oom.L qq4) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq61 := Oom.fuse_cancel _ _ _ _ _ _ qq60 (Oom.L qq40) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq62 := Oom.fuse_both _ _ _ _ _ _ qq61 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq63 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
                                                        have qq64 := Oom.fuse_cancel _ _ _ _ _ _ qq18 qq8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq65 := Oom.fuse_cancel _ _ _ _ _ _ qq64 (Oom.L (2 ^ c.R0) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have qq66 := Oom.fuse_both _ _ _ _ _ _ qq65 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq67 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R0 :))
                                                        have qq68 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R0)) (Oom.dot (Int.ofNat 1) qq8 Oom.dotZ)) :) qq67
                                                        have qq69 := Oom.fuse_pos _ _ _ _ _ _ qq66 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq68
                                                        have qq70 := Oom.fuse_left _ _ _ _ _ _ qq59 (Oom.L (2 ^ c.R0) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        let qq71 := Oom.L c.r0
                                                        have qq72 := Oom.fuse_cancel _ _ _ _ _ _ qq70 qq71 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq73 := Oom.fuse_both _ _ _ _ _ _ qq72 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq74 := Oom.fuse_neg _ _ _ _ _ _ qq73 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq69
                                                        have qq75 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq71 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R0)) Oom.dotZ))) :) _ qq63 qq74
                                                        have qq76 := Oom.fuse_cancel _ _ _ _ _ _ qq64 qq71 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have qq77 := Oom.fuse_both _ _ _ _ _ _ qq76 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq78 := Oom.fuse_pos _ _ _ _ _ _ qq77 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq75)
                                                        have qq79 := Oom.fuse_left _ _ _ _ _ _ qq59 qq71 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq80 := Oom.fuse_cancel _ _ _ _ _ _ qq79 (Oom.L qq3.P) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq81 := Oom.fuse_both _ _ _ _ _ _ qq80 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq82 := Oom.fuse_neg _ _ _ _ _ _ qq81 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq78
                                                        have qq83 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L qq3.P) (Oom.dot (Int.ofNat 1) qq71 Oom.dotZ)))) _
                                                          (Oom.Laws.L_leRow _ _ (@P_upper c g)) qq82
                                                        have qq84 := Oom.fuse_cancel _ _ _ _ _ _ qq64 (Oom.L qq3.P) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have qq85 := Oom.fuse_both _ _ _ _ _ _ qq84 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq86 := Oom.fuse_pos _ _ _ _ _ _ qq85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq83)
                                                        have qq87 := Oom.fuse_left _ _ _ _ _ _ qq59 (Oom.L qq3.P) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq88 := Oom.fuse_cancel _ _ _ _ _ _ qq87 (Oom.L qq4) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq89 := Oom.fuse_both _ _ _ _ _ _ qq88 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq90 := Oom.fuse_neg _ _ _ _ _ _ qq89 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq86
                                                        have qq91 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L qq4) (Oom.dot (Int.ofNat 1) (Oom.L qq3.P) Oom.dotZ)))) _
                                                          (Oom.Laws.L_leRow _ _ (@Base.P_m c.k c.M qq3)) qq90
                                                        have qq92 := Oom.fuse_cancel _ _ _ _ _ _ qq64 (Oom.L qq4) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have qq93 := Oom.fuse_both _ _ _ _ _ _ qq92 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq94 := Oom.fuse_pos _ _ _ _ _ _ qq93 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq91)
                                                        have qq95 := Oom.fuse_neg _ _ _ _ _ _ qq62 rfl rfl rfl false false qq94
                                                        have qq96 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L qq40) (Oom.dot (Int.ofNat 1) (Oom.L qq4) Oom.dotZ)))) _ qq58 qq95
                                                        have qq97 := Oom.fuse_cancel _ _ _ _ _ _ qq64 (Oom.L qq40) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have qq98 := Oom.fuse_both _ _ _ _ _ _ qq97 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq99 := Oom.fuse_pos _ _ _ _ _ _ qq98 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq96)
                                                        have qq100 := Oom.fuse_cancel _ _ _ _ _ _ qq87 (Oom.L qq41) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq101 := Oom.fuse_both _ _ _ _ _ _ qq100 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq102 := Oom.fuse_neg _ _ _ _ _ _ qq101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq86
                                                        have qq103 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L qq41) (Oom.dot (Int.ofNat 1) (Oom.L qq3.P) Oom.dotZ)))) _
                                                          (Oom.Laws.L_leRow _ _ (@Base.P_site c.k c.M qq3)) qq102
                                                        have qq104 := Oom.fuse_pos _ _ _ _ _ _ qq57 rfl rfl rfl true _ qq99 (Oom.FM.Forward.toHolds _ _ qq103)
                                                        have qq105 := Oom.fuse_neg _ _ _ _ _ _ qq53 rfl rfl rfl false false qq104
                                                        have qq106 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 2000000000000000000000000000000000001)
                                                        have qq107 := Oom.fuse_cancel _ _ _ _ _ _ qq106 qq8 (Int.negSucc 1) (Int.ofNat 1) rfl
                                                        have qq108 := Oom.fuse_both _ _ _ _ _ _ qq107 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
                                                        let qq110 := Oom.V (shield 1000000000000000000 * c.M)
                                                        have qq112 := fun (qq109 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq8 (Oom.dot (Int.negSucc 0) qq110 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ qq110 qq8 _ _ rfl) qq109)
                                                        have qq113 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                                        have qq114 := Oom.fuse_left _ _ _ _ _ _ qq113 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                        have qq115 := Oom.fuse_cancel _ _ _ _ _ _ qq114 qq110 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq116 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                                        have qq117 := Oom.fuse_both _ _ _ _ _ _ qq115 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) qq116
                                                        have qq118 := Oom.fuse_cancel _ _ _ _ _ _ qq18 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq119 := Oom.fuse_both _ _ _ _ _ _ qq118 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                        have qq122 := fun (qq120 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V
                                                          (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq120)
                                                        have qq123 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                                        have qq124 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right qq123)
                                                        have qq125 := Oom.fuse_cancel _ _ _ _ _ _ qq18 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq126 := Oom.fuse_both _ _ _ _ _ _ qq125 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                                        have qq127 := Oom.fuse_pos _ _ _ _ _ _ qq126 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq124
                                                        have qq128 := Oom.fuse_left _ _ _ _ _ _ qq6 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq129 := Oom.fuse_cancel _ _ _ _ _ _ qq128 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq130 := Oom.fuse_both _ _ _ _ _ _ qq129 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                                        have qq131 := Oom.fuse_neg _ _ _ _ _ _ qq130 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq127
                                                        have qq132 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq122 qq131)
                                                        have qq133 := Oom.fuse_pos _ _ _ _ _ _ qq119 rfl rfl rfl true _ Oom.miss_zero qq132
                                                        have qq134 := Oom.fuse_neg _ _ _ _ _ _ qq117 rfl rfl rfl false false qq133
                                                        have qq135 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq110 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) qq134
                                                        have qq136 := Oom.fuse_cancel _ _ _ _ _ _ qq18 qq110 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq137 := Oom.fuse_both _ _ _ _ _ _ qq136 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                                        have qq138 := Oom.fuse_pos _ _ _ _ _ _ qq137 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq135)
                                                        have qq139 := Oom.fuse_left _ _ _ _ _ _ qq6 qq110 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq140 := Oom.fuse_cancel _ _ _ _ _ _ qq139 qq8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq141 := Oom.fuse_both _ _ _ _ _ _ qq140 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) qq116
                                                        have qq142 := Oom.fuse_neg _ _ _ _ _ _ qq141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq138
                                                        have qq143 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq112 qq142)
                                                        have qq144 := Oom.fuse_pos _ _ _ _ _ _ qq108 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) qq143
                                                        have qq145 := Oom.fuse_cancel _ _ _ _ _ _ qq39 qq42 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq146 := Oom.fuse_both _ _ _ _ _ _ qq145 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                        have qq147 := Oom.fuse_neg _ _ _ _ _ _ qq146 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq144
                                                        have qq148 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ qq49 qq105 qq147)
                                                        have qq149 := Oom.fuse_cancel _ _ _ _ _ _ qq18 qq8 (Int.negSucc 1) (Int.ofNat 2) rfl
                                                        have qq150 := Oom.fuse_cancel _ _ _ _ _ _ qq149 qq42 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have qq151 := Oom.fuse_both _ _ _ _ _ _ qq150 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq152 := Oom.fuse_pos _ _ _ _ _ _ qq151 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq148
                                                        have qq153 := Oom.fuse_neg _ _ _ _ _ _ qq45 rfl rfl rfl false false qq152
                                                        have qq154 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq26 (Oom.dot (Int.ofNat 1) qq42 Oom.dotZ)))) _ (@Oom.Laws.L_leRow qq12 _
                                                          (@Oom.eq_le qq12 _ (@Nat.card_prod _ _))) qq153
                                                        have qq155 := Oom.fuse_cancel _ _ _ _ _ _ qq149 qq26 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have qq156 := Oom.fuse_both _ _ _ _ _ _ qq155 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq157 := Oom.fuse_pos _ _ _ _ _ _ qq156 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq154)
                                                        have qq158 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin (spool f)))
                                                        have qq159 := Oom.fuse_right _ _ _ _ _ _ qq7 qq8 (Int.ofNat 1000) (Int.negSucc 999) rfl
                                                        have qq160 := Oom.fuse_right _ _ _ _ _ _ qq159 qq10 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                        have qq161 := Oom.fuse_left _ _ _ _ _ _ qq160 (Oom.L (spool f)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                        have qq162 := Oom.fuse_cancel _ _ _ _ _ _ qq161 qq25 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq163 := Oom.fuse_both _ _ _ _ _ _ qq162 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq164 := Oom.fuse_cancel _ _ _ _ _ _ qq19 qq8 (Int.negSucc 999) (Int.ofNat 1000) rfl
                                                        have qq165 := Oom.fuse_cancel _ _ _ _ _ _ qq164 qq10 (Int.negSucc 103) (Int.ofNat 104) rfl
                                                        have qq166 := Oom.fuse_cancel _ _ _ _ _ _ qq165 (Oom.L (spool f)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq167 := Oom.fuse_both _ _ _ _ _ _ qq166 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        let qq169 := Oom.L (f.w * c.r0 ^ shield 1000)
                                                        let qq170 := Oom.L (c.r0 ^ shield 1000)
                                                        let qq171 := Oom.L f.w
                                                        have qq174 := fun (qq168 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq169 (Oom.dot (Int.ofNat 1) qq170 (Oom.dot (Int.ofNat 1) qq171 Oom.dotZ)))))
                                                          (qq172 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq169 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _
                                                          (@Oom.Order.ins _ qq169 _ _ _ (@Oom.Order.step _ _ qq171 qq170 _ _ rfl) rfl) qq168) qq172
                                                        have qq175 := Oom.fuse_left _ _ _ _ _ _ qq160 qq171 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq176 := Oom.fuse_left _ _ _ _ _ _ qq175 qq170 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                        have qq177 := Oom.fuse_cancel _ _ _ _ _ _ qq176 qq169 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq178 := Oom.fuse_both _ _ _ _ _ _ qq177 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq179 := Oom.fuse_left _ _ _ _ _ _ qq18 (Oom.V f.bits) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq180 := Oom.fuse_cancel _ _ _ _ _ _ qq179 qq8 (Int.negSucc 999) (Int.ofNat 1000) rfl
                                                        have qq181 := Oom.fuse_left _ _ _ _ _ _ qq180 qq10 (Int.negSucc 103) (Int.negSucc 103) rfl
                                                        have qq182 := Oom.fuse_left _ _ _ _ _ _ qq181 qq171 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                        have qq183 := Oom.fuse_cancel _ _ _ _ _ _ qq182 qq170 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have qq184 := Oom.fuse_both _ _ _ _ _ _ qq183 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq185 := Oom.fuse_right _ _ _ _ _ _ qq7 qq10 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                        let qq186 := Oom.L (f.d * c.s ^ shield 104)
                                                        have qq187 := Oom.fuse_left _ _ _ _ _ _ qq185 qq186 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq188 := Oom.fuse_cancel _ _ _ _ _ _ qq187 qq171 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq189 := Oom.fuse_both _ _ _ _ _ _ qq188 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        let qq191 := Oom.L (c.s ^ shield 104)
                                                        let qq193 := Oom.dot (Int.negSucc 0) qq186 Oom.dotZ
                                                        have qq195 := fun (qq190 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq186 (Oom.dot (Int.ofNat 1) qq191 (Oom.dot (Int.ofNat 1) (Oom.L f.d) Oom.dotZ)))))
                                                          (qq192 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU qq193)) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ qq186 _ _ _
                                                          (@Oom.Order.step _ _ _ qq191 _ _ rfl) rfl) qq190) qq192
                                                        have qq196 := Oom.fuse_left _ _ _ _ _ _ qq185 (Oom.L f.d) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq197 := Oom.fuse_left _ _ _ _ _ _ qq196 qq191 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                                        have qq198 := Oom.fuse_cancel _ _ _ _ _ _ qq197 qq186 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq199 := Oom.fuse_both _ _ _ _ _ _ qq198 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq200 := Oom.fuse_cancel _ _ _ _ _ _ qq179 qq10 (Int.negSucc 103) (Int.ofNat 104) rfl
                                                        have qq201 := Oom.fuse_left _ _ _ _ _ _ qq200 (Oom.L f.d) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq202 := Oom.fuse_cancel _ _ _ _ _ _ qq201 qq191 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq203 := Oom.fuse_both _ _ _ _ _ _ qq202 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq204 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.binary c f))
                                                        have qq205 := Oom.fuse_left _ _ _ _ _ _ qq7 (Oom.L (2 ^ f.bits) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq206 := Oom.fuse_cancel _ _ _ _ _ _ qq205 (Oom.L f.d) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq207 := Oom.fuse_both _ _ _ _ _ _ qq206 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq208 := Oom.fuse_cancel _ _ _ _ _ _ qq19 (Oom.L (2 ^ f.bits) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have qq209 := Oom.fuse_both _ _ _ _ _ _ qq208 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq210 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ f.bits :))
                                                        have qq211 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ f.bits)) (Oom.dot (Int.ofNat 1) (Oom.V f.bits) Oom.dotZ)) :) qq210
                                                        have qq212 := Oom.fuse_pos _ _ _ _ _ _ qq209 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq211
                                                        have qq213 := Oom.fuse_neg _ _ _ _ _ _ qq207 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq212
                                                        have qq214 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L f.d) (Oom.dot (Int.ofNat 1) (Oom.L
                                                          (2 ^ f.bits)) Oom.dotZ))) :) _ qq204 qq213
                                                        have qq215 := Oom.fuse_cancel _ _ _ _ _ _ qq19 (Oom.L f.d) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have qq216 := Oom.fuse_both _ _ _ _ _ _ qq215 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq217 := Oom.fuse_pos _ _ _ _ _ _ qq216 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq214)
                                                        have qq218 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ shield 104 :)) _ (shield_eq 104) (@Eq.refl Bool true)
                                                        have qq219 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 104)
                                                        have qq220 := Oom.fuse_right _ _ _ _ _ _ qq219 qq10 (Int.ofNat 104) (Int.negSucc 0) rfl
                                                        have qq221 := Oom.fuse_left _ _ _ _ _ _ qq220 (Oom.L c.s) (Int.ofNat 104) (Int.ofNat 1) rfl
                                                        have qq222 := Oom.fuse_cancel _ _ _ _ _ _ qq221 qq191 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq223 := Oom.fuse_both _ _ _ _ _ _ qq222 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq224 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                                                        have qq225 := Oom.fuse_right _ _ _ _ _ _ qq6 qq10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have qq226 := Oom.fuse_left _ _ _ _ _ _ qq225 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq227 := Oom.fuse_cancel _ _ _ _ _ _ qq226 (Oom.L c.s) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq228 := Oom.fuse_both _ _ _ _ _ _ qq227 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq229 := Oom.fuse_cancel _ _ _ _ _ _ qq18 qq10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq230 := Oom.fuse_cancel _ _ _ _ _ _ qq229 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have qq231 := Oom.fuse_both _ _ _ _ _ _ qq230 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq232 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
                                                        have qq233 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) (Oom.dot (Int.ofNat 1) qq10 Oom.dotZ)) :) qq232
                                                        have qq234 := Oom.fuse_pos _ _ _ _ _ _ qq231 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq233
                                                        have qq235 := Oom.fuse_neg _ _ _ _ _ _ qq228 rfl rfl rfl false false qq234
                                                        have qq236 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.s) (Oom.dot (Int.ofNat 1) (Oom.L
                                                          (2 ^ c.S)) Oom.dotZ))) :) _ qq224 qq235
                                                        have qq237 := Oom.fuse_cancel _ _ _ _ _ _ qq229 (Oom.L c.s) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have qq238 := Oom.fuse_both _ _ _ _ _ _ qq237 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq239 := Oom.fuse_pos _ _ _ _ _ _ qq238 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq236)
                                                        have qq240 := Oom.fuse_neg _ _ _ _ _ _ qq223 rfl rfl rfl false false qq239
                                                        have qq241 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104) (Int.ofNat 1)
                                                        have qq242 := Oom.fuse_right _ _ _ _ _ _ qq241 qq8 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                          (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
                                                        have qq243 := Oom.fuse_cancel _ _ _ _ _ _ qq242 qq10 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq244 := Oom.fuse_both _ _ _ _ _ _ qq243 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have qq245 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000)
                                                          (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                        have qq246 := Oom.fuse_cancel _ _ _ _ _ _ qq245 qq8 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq247 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                                        have qq248 := Oom.fuse_both _ _ _ _ _ _ qq246 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) qq247
                                                        have qq249 := Oom.fuse_pos _ _ _ _ _ _ qq248 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) qq143
                                                        let qq251 := Oom.V (shield 1000000000000000000 * c.dS)
                                                        have qq253 := fun (qq250 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq10 (Oom.dot (Int.negSucc 0) qq251 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ qq251 qq10 _ _ rfl) qq250)
                                                        have qq254 := Oom.fuse_right _ _ _ _ _ _ qq6 qq8 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                          (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                                                        have qq255 := Oom.fuse_left _ _ _ _ _ _ qq254 qq251 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have qq256 := Oom.fuse_cancel _ _ _ _ _ _ qq255 qq10 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq257 := Oom.fuse_both _ _ _ _ _ _ qq256 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq258 := Oom.fuse_right _ _ _ _ _ _ qq113 qq8 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                        have qq259 := Oom.fuse_left _ _ _ _ _ _ qq258 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                                                        have qq260 := Oom.fuse_cancel _ _ _ _ _ _ qq259 qq251 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq261 := Oom.fuse_both _ _ _ _ _ _ qq260 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        let qq263 := Oom.V (shield 1000000000000000000 * c.R)
                                                        have qq265 := fun (qq262 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) qq263 Oom.dotZ)))) => Oom.Laws.V_le _ _
                                                          (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ qq263 _ _ _ rfl) qq262)
                                                        have qq266 := Oom.fuse_right _ _ _ _ _ _ qq6 qq8 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                                                        have qq267 := Oom.fuse_left _ _ _ _ _ _ qq266 qq263 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq268 := Oom.fuse_cancel _ _ _ _ _ _ qq267 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq269 := Oom.fuse_both _ _ _ _ _ _ qq268 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq270 := Oom.fuse_right _ _ _ _ _ _ qq113 qq8 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                        have qq271 := Oom.fuse_left _ _ _ _ _ _ qq270 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                                        have qq272 := Oom.fuse_cancel _ _ _ _ _ _ qq271 qq263 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq273 := Oom.fuse_both _ _ _ _ _ _ qq272 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq276 := fun (qq274 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) (Oom.V
                                                          (shield 1000000000000000000 * c.R0)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq274)
                                                        have qq277 := Oom.fuse_right _ _ _ _ _ _ qq6 qq8 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                                        have qq278 := Oom.fuse_left _ _ _ _ _ _ qq277 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq279 := Oom.fuse_cancel _ _ _ _ _ _ qq278 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq280 := Oom.fuse_both _ _ _ _ _ _ qq279 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq281 := Oom.fuse_cancel _ _ _ _ _ _ qq18 qq8 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                                        have qq282 := Oom.fuse_cancel _ _ _ _ _ _ qq281 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq283 := Oom.fuse_both _ _ _ _ _ _ qq282 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq284 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R0)) (Oom.dot
                                                          (Int.negSucc 999999999999999999) qq8 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                                        have qq285 := Oom.fuse_pos _ _ _ _ _ _ qq283 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq284
                                                        have qq286 := Oom.fuse_neg _ _ _ _ _ _ qq280 rfl rfl rfl false false qq285
                                                        have qq287 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq276 qq286)
                                                        have qq288 := Oom.fuse_cancel _ _ _ _ _ _ qq281 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq289 := Oom.fuse_both _ _ _ _ _ _ qq288 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq290 := Oom.fuse_pos _ _ _ _ _ _ qq289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq287
                                                        have qq291 := Oom.fuse_neg _ _ _ _ _ _ qq273 rfl rfl rfl false false qq290
                                                        have qq292 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq263 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) qq291
                                                        have qq293 := Oom.fuse_cancel _ _ _ _ _ _ qq18 qq8 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                                                        have qq294 := Oom.fuse_cancel _ _ _ _ _ _ qq293 qq263 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq295 := Oom.fuse_both _ _ _ _ _ _ qq294 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq296 := Oom.fuse_pos _ _ _ _ _ _ qq295 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq292)
                                                        have qq297 := Oom.fuse_neg _ _ _ _ _ _ qq269 rfl rfl rfl false false qq296
                                                        have qq298 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq265 qq297)
                                                        have qq299 := Oom.fuse_cancel _ _ _ _ _ _ qq293 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq300 := Oom.fuse_both _ _ _ _ _ _ qq299 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq301 := Oom.fuse_pos _ _ _ _ _ _ qq300 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq298
                                                        have qq302 := Oom.fuse_neg _ _ _ _ _ _ qq261 rfl rfl rfl false false qq301
                                                        have qq303 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq251 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                                          (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) qq302
                                                        have qq304 := Oom.fuse_cancel _ _ _ _ _ _ qq18 qq8 (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                                          (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                                                        have qq305 := Oom.fuse_cancel _ _ _ _ _ _ qq304 qq251 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq306 := Oom.fuse_both _ _ _ _ _ _ qq305 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq307 := Oom.fuse_pos _ _ _ _ _ _ qq306 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq303)
                                                        have qq308 := Oom.fuse_neg _ _ _ _ _ _ qq257 rfl rfl rfl false false qq307
                                                        have qq309 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq253 qq308)
                                                        have qq310 := Oom.fuse_pos _ _ _ _ _ _ qq244 rfl rfl rfl true _ qq249 qq309
                                                        have qq311 := Oom.fuse_right _ _ _ _ _ _ qq6 qq10 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                        have qq312 := Oom.fuse_cancel _ _ _ _ _ _ qq311 qq191 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq313 := Oom.fuse_both _ _ _ _ _ _ qq312 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                        have qq314 := Oom.fuse_neg _ _ _ _ _ _ qq313 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq310
                                                        let qq315 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq191 Oom.dotZ)
                                                        have qq316 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq191 (Oom.dot (Int.ofNat 104) (Oom.L c.s) Oom.dotZ))))
                                                          (Oom.Miss false qq315) _ qq218 qq240 qq314
                                                        have qq317 := Oom.fuse_pos _ _ _ _ _ _ qq203 rfl rfl rfl true _ qq217 (Oom.FM.Forward.toHolds _ _ qq316)
                                                        have qq318 := Oom.fuse_neg _ _ _ _ _ _ qq199 rfl rfl rfl false false qq317
                                                        have qq319 := Oom.fuse_left _ _ _ _ _ _ qq241 (Oom.V f.bits) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq320 := Oom.fuse_right _ _ _ _ _ _ qq319 qq8 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                          (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
                                                        have qq321 := Oom.fuse_cancel _ _ _ _ _ _ qq320 qq10 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq322 := Oom.fuse_both _ _ _ _ _ _ qq321 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have qq323 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                                                        have qq324 := Oom.fuse_left _ _ _ _ _ _ qq323 (Oom.V f.bits) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have qq325 := Oom.fuse_cancel _ _ _ _ _ _ qq324 qq8 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq326 := Oom.fuse_both _ _ _ _ _ _ qq325 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999)
                                                          (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) qq247
                                                        have qq327 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                                        have qq328 := Oom.fuse_cancel _ _ _ _ _ _ qq327 (Oom.V f.bits) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq329 := Oom.fuse_both _ _ _ _ _ _ qq328 Oom.dotU (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 0)
                                                          (Int.negSucc 0) qq247
                                                        have qq330 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor f.bits)
                                                        have qq331 := Oom.fuse_pos _ _ _ _ _ _ qq329 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) qq330
                                                        have qq332 := Oom.fuse_pos _ _ _ _ _ _ qq326 rfl rfl rfl true _ qq331 qq143
                                                        have qq333 := Oom.fuse_pos _ _ _ _ _ _ qq322 rfl rfl rfl true _ qq332 qq309
                                                        have qq334 := Oom.fuse_cancel _ _ _ _ _ _ qq185 qq186 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq335 := Oom.fuse_both _ _ _ _ _ _ qq334 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have qq336 := Oom.fuse_neg _ _ _ _ _ _ qq335 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq333
                                                        have qq337 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ qq195 qq318 qq336)
                                                        have qq338 := Oom.fuse_cancel _ _ _ _ _ _ qq19 qq10 (Int.negSucc 103) (Int.ofNat 104) rfl
                                                        have qq339 := Oom.fuse_cancel _ _ _ _ _ _ qq338 qq186 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have qq340 := Oom.fuse_both _ _ _ _ _ _ qq339 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq341 := Oom.fuse_pos _ _ _ _ _ _ qq340 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq337
                                                        have qq342 := Oom.fuse_neg _ _ _ _ _ _ qq189 rfl rfl rfl false false qq341
                                                        have qq343 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq171 (Oom.dot (Int.ofNat 1) qq186 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                                                          (@Oom.eq_le _ _ (@Focus.w_eq c f))) qq342
                                                        have qq344 := Oom.fuse_cancel _ _ _ _ _ _ qq338 qq171 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have qq345 := Oom.fuse_both _ _ _ _ _ _ qq344 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq346 := Oom.fuse_pos _ _ _ _ _ _ qq345 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq343)
                                                        have qq347 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r0 ^ shield 1000 :)) _ (shield_eq 1000) (@Eq.refl Bool true)
                                                        have qq348 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000)
                                                        have qq349 := Oom.fuse_right _ _ _ _ _ _ qq348 qq8 (Int.ofNat 1000) (Int.negSucc 0) rfl
                                                        have qq350 := Oom.fuse_left _ _ _ _ _ _ qq349 qq71 (Int.ofNat 1000) (Int.ofNat 1) rfl
                                                        have qq351 := Oom.fuse_cancel _ _ _ _ _ _ qq350 qq170 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq352 := Oom.fuse_both _ _ _ _ _ _ qq351 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq353 := Oom.fuse_neg _ _ _ _ _ _ qq352 rfl rfl rfl false false qq78
                                                        have qq354 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000) (Int.ofNat 1000000000000000000000000000000000000001)
                                                        have qq355 := Oom.fuse_cancel _ _ _ _ _ _ qq354 qq8 (Int.negSucc 999) (Int.ofNat 1) rfl
                                                        have qq356 := Oom.fuse_both _ _ _ _ _ _ qq355 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
                                                        have qq357 := Oom.fuse_pos _ _ _ _ _ _ qq356 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) qq143
                                                        have qq358 := Oom.fuse_right _ _ _ _ _ _ qq6 qq8 (Int.ofNat 1000) (Int.negSucc 999) rfl
                                                        have qq359 := Oom.fuse_cancel _ _ _ _ _ _ qq358 qq170 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq360 := Oom.fuse_both _ _ _ _ _ _ qq359 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                        have qq361 := Oom.fuse_neg _ _ _ _ _ _ qq360 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq357
                                                        have qq362 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq170 (Oom.dot (Int.ofNat 1000) qq71 Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                                          (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq170 Oom.dotZ))) _ qq347 qq353 qq361
                                                        have qq363 := Oom.fuse_pos _ _ _ _ _ _ qq184 rfl rfl rfl true _ qq346 (Oom.FM.Forward.toHolds _ _ qq362)
                                                        have qq364 := Oom.fuse_neg _ _ _ _ _ _ qq178 rfl rfl rfl false false qq363
                                                        have qq365 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001000) (Int.ofNat 1)
                                                        have qq366 := Oom.fuse_left _ _ _ _ _ _ qq365 (Oom.V f.bits) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have qq367 := Oom.fuse_cancel _ _ _ _ _ _ qq366 qq8 (Int.negSucc 104000000000000000000000000000000000000000000000000000999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq368 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000)
                                                        have qq369 := Oom.fuse_both _ _ _ _ _ _ qq367 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999)
                                                          (Int.negSucc 104000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000) qq368
                                                        have qq370 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001000000000000000000000000000000000000001)
                                                        have qq371 := Oom.fuse_cancel _ _ _ _ _ _ qq370 (Oom.V f.bits) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq372 := Oom.fuse_both _ _ _ _ _ _ qq371 Oom.dotU (Int.negSucc 104000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000) (Int.ofNat 0)
                                                          (Int.negSucc 0) qq368
                                                        have qq373 := Oom.fuse_pos _ _ _ _ _ _ qq372 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) qq330
                                                        have qq374 := Oom.fuse_pos _ _ _ _ _ _ qq369 rfl rfl rfl true _ qq373 qq143
                                                        have qq375 := Oom.fuse_both _ _ _ _ _ _ qq319 qq8 (Int.negSucc 999) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                          (Int.negSucc 104000000000000000000000000000000000000000000000000000999) rfl
                                                        have qq376 := Oom.fuse_cancel _ _ _ _ _ _ qq375 qq10 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq377 := Oom.fuse_both _ _ _ _ _ _ qq376 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have qq378 := Oom.fuse_pos _ _ _ _ _ _ qq377 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ qq374 qq309
                                                        have qq379 := Oom.fuse_cancel _ _ _ _ _ _ qq160 qq169 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq380 := Oom.fuse_both _ _ _ _ _ _ qq379 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have qq381 := Oom.fuse_neg _ _ _ _ _ _ qq380 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq378
                                                        have qq382 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ qq174 qq364 qq381)
                                                        have qq383 := Oom.fuse_cancel _ _ _ _ _ _ qq165 qq169 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have qq384 := Oom.fuse_both _ _ _ _ _ _ qq383 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq385 := Oom.fuse_pos _ _ _ _ _ _ qq384 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq382
                                                        have qq386 := Oom.fuse_left _ _ _ _ _ _ qq160 qq169 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq387 := Oom.fuse_cancel _ _ _ _ _ _ qq386 (Oom.L (spool f)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq388 := Oom.fuse_both _ _ _ _ _ _ qq387 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq389 := Oom.fuse_neg _ _ _ _ _ _ qq388 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq385
                                                        have qq390 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (spool f)) (Oom.dot (Int.ofNat 1) qq169 Oom.dotZ)))) _
                                                          (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) qq389
                                                        have qq391 := Oom.fuse_pos _ _ _ _ _ _ qq167 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq390)
                                                        have qq392 := Oom.fuse_neg _ _ _ _ _ _ qq163 rfl rfl rfl false false qq391
                                                        have qq393 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq25 (Oom.dot (Int.ofNat 1) (Oom.L (spool f)) Oom.dotZ)))) _ qq158 qq392
                                                        have qq394 := Oom.fuse_pos _ _ _ _ _ _ qq38 rfl rfl rfl true _ qq157 (Oom.FM.Forward.toHolds _ _ qq393)
                                                        have qq395 := Oom.fuse_neg _ _ _ _ _ _ qq33 rfl rfl rfl false false qq394
                                                        have qq396 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001002) (Int.ofNat 1)
                                                        have qq397 := Oom.fuse_left _ _ _ _ _ _ qq396 (Oom.V f.bits) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have qq398 := Oom.fuse_cancel _ _ _ _ _ _ qq397 qq8 (Int.negSucc 104000000000000000000000000000000000000000000000000001001) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq399 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000)
                                                        have qq400 := Oom.fuse_both _ _ _ _ _ _ qq398 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999)
                                                          (Int.negSucc 104000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000) qq399
                                                        have qq401 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001002000000000000000000000000000000000001)
                                                        have qq402 := Oom.fuse_cancel _ _ _ _ _ _ qq401 (Oom.V f.bits) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq403 := Oom.fuse_both _ _ _ _ _ _ qq402 Oom.dotU (Int.negSucc 104000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000) (Int.ofNat 0)
                                                          (Int.negSucc 0) qq399
                                                        have qq404 := Oom.fuse_pos _ _ _ _ _ _ qq403 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) qq330
                                                        have qq405 := Oom.fuse_pos _ _ _ _ _ _ qq400 rfl rfl rfl true _ qq404 qq143
                                                        have qq406 := Oom.fuse_both _ _ _ _ _ _ qq319 qq8 (Int.negSucc 1001) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                                          (Int.negSucc 104000000000000000000000000000000000000000000000000001001) rfl
                                                        have qq407 := Oom.fuse_cancel _ _ _ _ _ _ qq406 qq10 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq408 := Oom.fuse_both _ _ _ _ _ _ qq407 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have qq409 := Oom.fuse_pos _ _ _ _ _ _ qq408 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ qq405 qq309
                                                        have qq410 := Oom.fuse_cancel _ _ _ _ _ _ qq11 qq13 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq411 := Oom.fuse_both _ _ _ _ _ _ qq410 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have qq412 := Oom.fuse_neg _ _ _ _ _ _ qq411 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq409
                                                        have qq413 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ qq29 qq395 qq412)
                                                        have qq414 := Oom.fuse_pos _ _ _ _ _ _ qq23 rfl rfl rfl true _ Oom.miss_zero qq413
                                                        have qq415 := Oom.fuse_neg _ _ _ _ _ _ qq17 rfl rfl rfl false false qq414
                                                        have qq416 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 18998)
                                                        have qq417 := Oom.fuse_cancel _ _ _ _ _ _ qq416 (Oom.V f.bits) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have qq418 := Oom.fuse_both _ _ _ _ _ _ qq417 qq8 (Int.ofNat 1002) (Int.negSucc 19999) (Int.negSucc 0) rfl
                                                        have qq419 := Oom.fuse_cancel _ _ _ _ _ _ qq418 qq10 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                        have qq420 := Oom.fuse_cancel _ _ _ _ _ _ qq419 qq15 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq421 := Oom.fuse_both _ _ _ _ _ _ qq420 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq422 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000)
                                                        have qq423 := Oom.fuse_cancel _ _ _ _ _ _ qq422 qq8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq424 := Oom.fuse_both _ _ _ _ _ _ qq423 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
                                                        have qq425 := Oom.fuse_pos _ _ _ _ _ _ qq424 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) qq143
                                                        let qq427 := Oom.L (qq2 * f.w)
                                                        have qq430 := Oom.fuse_right _ _ _ _ _ _ qq6 (Oom.V f.bits) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq431 := Oom.fuse_right _ _ _ _ _ _ qq430 qq8 (Int.negSucc 19999) (Int.ofNat 20000) rfl
                                                        have qq432 := Oom.fuse_right _ _ _ _ _ _ qq431 qq10 (Int.negSucc 103) (Int.ofNat 104) rfl
                                                        have qq433 := Oom.fuse_left _ _ _ _ _ _ qq432 qq427 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have qq434 := Oom.fuse_cancel _ _ _ _ _ _ qq433 qq15 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq435 := Oom.fuse_both _ _ _ _ _ _ qq434 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq436 := Oom.fuse_cancel _ _ _ _ _ _ qq18 (Oom.V f.bits) (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have qq437 := Oom.fuse_cancel _ _ _ _ _ _ qq436 qq8 (Int.ofNat 20000) (Int.negSucc 19999) rfl
                                                        have qq438 := Oom.fuse_cancel _ _ _ _ _ _ qq437 qq10 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                        have qq439 := Oom.fuse_cancel _ _ _ _ _ _ qq438 qq427 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq440 := Oom.fuse_both _ _ _ _ _ _ qq439 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq441 := Oom.Laws.L_mulRow_lo _ _ _ (@Eq.refl ℕ (qq2 * f.w))
                                                        have qq442 := Oom.fuse_left _ _ _ _ _ _ qq432 qq171 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq443 := Oom.fuse_left _ _ _ _ _ _ qq442 (Oom.L qq2) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have qq444 := Oom.fuse_cancel _ _ _ _ _ _ qq443 qq427 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq445 := Oom.fuse_both _ _ _ _ _ _ qq444 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq446 := Oom.fuse_left _ _ _ _ _ _ qq18 (Oom.V f.bits) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq447 := Oom.fuse_cancel _ _ _ _ _ _ qq446 qq8 (Int.ofNat 20000) (Int.negSucc 19999) rfl
                                                        have qq448 := Oom.fuse_left _ _ _ _ _ _ qq447 qq10 (Int.ofNat 104) (Int.ofNat 104) rfl
                                                        have qq449 := Oom.fuse_left _ _ _ _ _ _ qq448 qq171 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have qq450 := Oom.fuse_cancel _ _ _ _ _ _ qq449 (Oom.L qq2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq451 := Oom.fuse_both _ _ _ _ _ _ qq450 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq454 := fun (qq452 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq171 qq193))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _
                                                          (@Focus.w_eq c f))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ qq186 qq171 _ qq193 rfl) qq452)
                                                        have qq455 := Oom.fuse_right _ _ _ _ _ _ qq430 qq10 (Int.negSucc 103) (Int.ofNat 104) rfl
                                                        have qq456 := Oom.fuse_left _ _ _ _ _ _ qq455 qq186 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq457 := Oom.fuse_cancel _ _ _ _ _ _ qq456 qq171 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq458 := Oom.fuse_both _ _ _ _ _ _ qq457 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq463 := fun (qq459 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq186 (Oom.dot (Int.negSucc 0) qq191 (Oom.dot (Int.negSucc 0) (Oom.L f.d) Oom.dotZ)))))
                                                          (qq460 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L f.d) Oom.dotZ))) (qq461 : Oom.Miss false qq315) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ qq186 _ _ _ (@Oom.Order.step _ _ _ qq191 _ _ rfl) rfl) qq459) qq460 qq461
                                                        have qq464 := Oom.fuse_left _ _ _ _ _ _ qq455 (Oom.L f.d) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq465 := Oom.fuse_left _ _ _ _ _ _ qq464 qq191 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have qq466 := Oom.fuse_cancel _ _ _ _ _ _ qq465 qq186 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq467 := Oom.fuse_both _ _ _ _ _ _ qq466 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq468 := Oom.fuse_cancel _ _ _ _ _ _ qq446 qq10 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                        have qq469 := Oom.fuse_left _ _ _ _ _ _ qq468 (Oom.L f.d) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq470 := Oom.fuse_cancel _ _ _ _ _ _ qq469 qq191 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq471 := Oom.fuse_both _ _ _ _ _ _ qq470 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq473 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.binary c f))
                                                        have qq475 := fun (qq472 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L f.d) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ f.bits)) Oom.dotZ))) :)) =>
                                                          Oom.Laws.L_leRow _ _ qq473 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq472)
                                                        have qq476 := Oom.fuse_left _ _ _ _ _ _ qq430 (Oom.L (2 ^ f.bits) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq477 := Oom.fuse_cancel _ _ _ _ _ _ qq476 (Oom.L f.d) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq478 := Oom.fuse_both _ _ _ _ _ _ qq477 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq479 := Oom.fuse_cancel _ _ _ _ _ _ qq436 (Oom.L (2 ^ f.bits) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq480 := Oom.fuse_both _ _ _ _ _ _ qq479 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq481 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ f.bits :))
                                                        have qq482 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ f.bits)) (Oom.dot (Int.negSucc 0) (Oom.V f.bits) Oom.dotZ)) :) qq481
                                                        have qq483 := Oom.fuse_pos _ _ _ _ _ _ qq480 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq482
                                                        have qq484 := Oom.fuse_neg _ _ _ _ _ _ qq478 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false qq483
                                                        have qq485 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq475 qq484)
                                                        have qq486 := Oom.fuse_cancel _ _ _ _ _ _ qq436 (Oom.L f.d) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq487 := Oom.fuse_both _ _ _ _ _ _ qq486 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq488 := Oom.fuse_pos _ _ _ _ _ _ qq487 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq485
                                                        have qq489 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ shield 104 :)) _ (shield_eq 104) (@Eq.refl Bool true)
                                                        have qq490 := Oom.fuse_right _ _ _ _ _ _ qq219 qq10 (Int.negSucc 103) (Int.ofNat 1) rfl
                                                        have qq491 := Oom.fuse_left _ _ _ _ _ _ qq490 (Oom.L c.s) (Int.negSucc 103) (Int.negSucc 0) rfl
                                                        have qq492 := Oom.fuse_cancel _ _ _ _ _ _ qq491 qq191 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq493 := Oom.fuse_both _ _ _ _ _ _ qq492 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq496 := fun (qq494 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.s) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) Oom.dotZ))) :)) =>
                                                          Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) qq494)
                                                        have qq497 := Oom.fuse_right _ _ _ _ _ _ qq6 qq10 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq498 := Oom.fuse_left _ _ _ _ _ _ qq497 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq499 := Oom.fuse_cancel _ _ _ _ _ _ qq498 (Oom.L c.s) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq500 := Oom.fuse_both _ _ _ _ _ _ qq499 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq501 := Oom.fuse_cancel _ _ _ _ _ _ qq18 qq10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have qq502 := Oom.fuse_cancel _ _ _ _ _ _ qq501 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq503 := Oom.fuse_both _ _ _ _ _ _ qq502 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq504 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
                                                        have qq505 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) (Oom.dot (Int.negSucc 0) qq10 Oom.dotZ)) :) qq504
                                                        have qq506 := Oom.fuse_pos _ _ _ _ _ _ qq503 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq505
                                                        have qq507 := Oom.fuse_neg _ _ _ _ _ _ qq500 rfl rfl rfl false false qq506
                                                        have qq508 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq496 qq507)
                                                        have qq509 := Oom.fuse_cancel _ _ _ _ _ _ qq501 (Oom.L c.s) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq510 := Oom.fuse_both _ _ _ _ _ _ qq509 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq511 := Oom.fuse_pos _ _ _ _ _ _ qq510 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq508
                                                        have qq512 := Oom.fuse_neg _ _ _ _ _ _ qq493 rfl rfl rfl false false qq511
                                                        have qq513 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq191 (Oom.dot (Int.negSucc 103) (Oom.L c.s) Oom.dotZ)))) _ qq489 qq512
                                                        have qq514 := Oom.fuse_pos _ _ _ _ _ _ qq471 rfl rfl rfl true _ qq488 (Oom.FM.Forward.toHolds _ _ qq513)
                                                        have qq515 := Oom.fuse_neg _ _ _ _ _ _ qq467 rfl rfl rfl false false qq514
                                                        have qq516 := Oom.fuse_right _ _ _ _ _ _ qq18 (Oom.V f.bits) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq517 := Oom.fuse_cancel _ _ _ _ _ _ qq516 (Oom.L f.d) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq518 := Oom.fuse_both _ _ _ _ _ _ qq517 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                        have qq519 := Oom.fuse_both _ _ _ _ _ _ qq19 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                        have qq520 := Oom.fuse_pos _ _ _ _ _ _ qq519 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) qq330
                                                        have qq521 := Oom.fuse_pos _ _ _ _ _ _ qq518 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ qq520 qq485
                                                        let qq522 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq186 (Oom.dot (Int.negSucc 103) qq10 (Oom.dot (Int.negSucc 0) (Oom.V f.bits) Oom.dotZ)))
                                                        have qq523 := Oom.FM.Forward.constImp (Oom.Miss false qq522) _ qq521
                                                        have qq524 := Oom.fuse_right _ _ _ _ _ _ qq18 qq10 (Int.negSucc 103) (Int.negSucc 103) rfl
                                                        have qq525 := Oom.fuse_cancel _ _ _ _ _ _ qq524 qq191 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq526 := Oom.fuse_both _ _ _ _ _ _ qq525 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                        have qq527 := Oom.fuse_pos _ _ _ _ _ _ qq248 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) qq143
                                                        have qq528 := Oom.fuse_pos _ _ _ _ _ _ qq244 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ qq527 qq309
                                                        have qq529 := Oom.fuse_pos _ _ _ _ _ _ qq526 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ qq528 (Oom.FM.Forward.toHolds _ _ qq513)
                                                        have qq530 := Oom.FM.Forward.constImp (Oom.Miss false qq522) _ qq529
                                                        have qq531 := Oom.FM.Forward.lift3 _ _ _ _ qq463 qq515 qq523 qq530
                                                        have qq532 := Oom.fuse_cancel _ _ _ _ _ _ qq436 qq10 (Int.ofNat 104) (Int.negSucc 103) rfl
                                                        have qq533 := Oom.fuse_cancel _ _ _ _ _ _ qq532 qq186 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq534 := Oom.fuse_both _ _ _ _ _ _ qq533 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq535 := Oom.fuse_pos _ _ _ _ _ _ qq534 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq531)
                                                        have qq536 := Oom.fuse_neg _ _ _ _ _ _ qq458 rfl rfl rfl false false qq535
                                                        have qq537 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq454 qq536)
                                                        have qq538 := Oom.fuse_cancel _ _ _ _ _ _ qq532 qq171 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq539 := Oom.fuse_both _ _ _ _ _ _ qq538 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq540 := Oom.fuse_pos _ _ _ _ _ _ qq539 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq537
                                                        let qq542 := Oom.L (c.r0 ^ shield 20000)
                                                        have qq543 := Oom.eq_le _ qq2 (@Eq.refl ℕ (c.r0 ^ shield 20000 :))
                                                        have qq545 := fun (qq541 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L qq2) (Oom.dot (Int.negSucc 0) qq542 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ qq543
                                                          (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ qq542 _ _ _ rfl) qq541)
                                                        have qq546 := Oom.fuse_right _ _ _ _ _ _ qq6 qq8 (Int.negSucc 19999) (Int.ofNat 20000) rfl
                                                        have qq547 := Oom.fuse_left _ _ _ _ _ _ qq546 qq542 (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq548 := Oom.fuse_cancel _ _ _ _ _ _ qq547 (Oom.L qq2) (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq549 := Oom.fuse_both _ _ _ _ _ _ qq548 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq550 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r0 ^ shield 20000 :)) _ (shield_eq 20000) (@Eq.refl Bool true)
                                                        have qq551 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20000)
                                                        have qq552 := Oom.fuse_right _ _ _ _ _ _ qq551 qq8 (Int.negSucc 19999) (Int.ofNat 1) rfl
                                                        have qq553 := Oom.fuse_left _ _ _ _ _ _ qq552 qq71 (Int.negSucc 19999) (Int.negSucc 0) rfl
                                                        have qq554 := Oom.fuse_cancel _ _ _ _ _ _ qq553 qq542 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq555 := Oom.fuse_both _ _ _ _ _ _ qq554 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq558 := fun (qq556 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq71 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R0)) Oom.dotZ))) :)) =>
                                                          Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.r0_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ qq71 _ _ rfl) qq556)
                                                        have qq559 := Oom.fuse_right _ _ _ _ _ _ qq6 qq8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq560 := Oom.fuse_left _ _ _ _ _ _ qq559 (Oom.L (2 ^ c.R0) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                                                        have qq561 := Oom.fuse_cancel _ _ _ _ _ _ qq560 qq71 (Int.ofNat 1) (Int.ofNat 1) rfl
                                                        have qq562 := Oom.fuse_both _ _ _ _ _ _ qq561 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                                        have qq563 := Oom.fuse_cancel _ _ _ _ _ _ qq18 qq8 (Int.ofNat 1) (Int.negSucc 0) rfl
                                                        have qq564 := Oom.fuse_cancel _ _ _ _ _ _ qq563 (Oom.L (2 ^ c.R0) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq565 := Oom.fuse_both _ _ _ _ _ _ qq564 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq566 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R0 :))
                                                        have qq567 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R0)) (Oom.dot (Int.negSucc 0) qq8 Oom.dotZ)) :) qq566
                                                        have qq568 := Oom.fuse_pos _ _ _ _ _ _ qq565 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq567
                                                        have qq569 := Oom.fuse_neg _ _ _ _ _ _ qq562 rfl rfl rfl false false qq568
                                                        have qq570 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq558 qq569)
                                                        have qq571 := Oom.fuse_cancel _ _ _ _ _ _ qq563 qq71 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq572 := Oom.fuse_both _ _ _ _ _ _ qq571 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq573 := Oom.fuse_pos _ _ _ _ _ _ qq572 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero qq570
                                                        have qq574 := Oom.fuse_neg _ _ _ _ _ _ qq555 rfl rfl rfl false false qq573
                                                        have qq575 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq542 (Oom.dot (Int.negSucc 19999) qq71 Oom.dotZ)))) _ qq550 qq574
                                                        have qq576 := Oom.fuse_cancel _ _ _ _ _ _ qq18 qq8 (Int.ofNat 20000) (Int.negSucc 19999) rfl
                                                        have qq577 := Oom.fuse_cancel _ _ _ _ _ _ qq576 qq542 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq578 := Oom.fuse_both _ _ _ _ _ _ qq577 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                                        have qq579 := Oom.fuse_pos _ _ _ _ _ _ qq578 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq575)
                                                        have qq580 := Oom.fuse_neg _ _ _ _ _ _ qq549 rfl rfl rfl false false qq579
                                                        have qq581 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq545 qq580)
                                                        have qq582 := Oom.fuse_pos _ _ _ _ _ _ qq451 rfl rfl rfl true _ qq540 qq581
                                                        have qq583 := Oom.fuse_neg _ _ _ _ _ _ qq445 rfl rfl rfl false false qq582
                                                        have qq584 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000) (Int.ofNat 20000000000000000000000000000000000000001)
                                                        have qq585 := Oom.fuse_cancel _ _ _ _ _ _ qq584 qq8 (Int.negSucc 19999) (Int.ofNat 1) rfl
                                                        have qq586 := Oom.fuse_both _ _ _ _ _ _ qq585 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
                                                        have qq587 := Oom.fuse_pos _ _ _ _ _ _ qq586 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) qq143
                                                        have qq588 := Oom.fuse_right _ _ _ _ _ _ qq18 qq8 (Int.negSucc 19999) (Int.negSucc 19999) rfl
                                                        have qq589 := Oom.fuse_cancel _ _ _ _ _ _ qq588 (Oom.L qq2) (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq590 := Oom.fuse_both _ _ _ _ _ _ qq589 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                                        have qq591 := Oom.fuse_pos _ _ _ _ _ _ qq590 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ qq587 qq581
                                                        let qq592 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq427 (Oom.dot (Int.negSucc 103) qq10 (Oom.dot (Int.negSucc 19999) qq8 (Oom.dot (Int.negSucc 0)
                                                          (Oom.V f.bits) Oom.dotZ))))
                                                        have qq593 := Oom.FM.Forward.constImp (Oom.Miss false qq592) _ qq591
                                                        have qq594 := Oom.fuse_right _ _ _ _ _ _ qq516 qq10 (Int.negSucc 103) (Int.negSucc 103) rfl
                                                        have qq595 := Oom.fuse_cancel _ _ _ _ _ _ qq594 qq171 (Int.negSucc 0) (Int.ofNat 1) rfl
                                                        have qq596 := Oom.fuse_both _ _ _ _ _ _ qq595 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                                        have qq597 := Oom.fuse_pos _ _ _ _ _ _ qq329 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) qq330
                                                        have qq598 := Oom.fuse_pos _ _ _ _ _ _ qq326 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ qq597 qq143
                                                        have qq599 := Oom.fuse_pos _ _ _ _ _ _ qq322 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ qq598 qq309
                                                        have qq600 := Oom.fuse_pos _ _ _ _ _ _ qq596 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ qq599 qq537
                                                        have qq601 := Oom.FM.Forward.constImp (Oom.Miss false qq592) _ qq600
                                                        have qq602 := Oom.FM.Forward.lift3 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq427 (Oom.dot (Int.negSucc 0) (Oom.L qq2) (Oom.dot
                                                          (Int.negSucc 0) qq171 Oom.dotZ))))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L qq2) Oom.dotZ))) (Oom.Miss false (Oom.dot
                                                          (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq171 Oom.dotZ))) _ qq441 qq583 qq593 qq601
                                                        have qq603 := Oom.fuse_pos _ _ _ _ _ _ qq440 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ qq602)
                                                        have qq604 := Oom.fuse_neg _ _ _ _ _ _ qq435 rfl rfl rfl true true qq603
                                                        have qq608 := fun (qq1 : Nat.lt (qq2 * f.w) qq5) => have qq429 := (fun (qq426 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) qq15 (Oom.dot
                                                          (Int.negSucc 0) qq427 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ qq1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ qq427 qq15 _ _ rfl) qq426) :);
                                                          have qq605 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ qq429 qq604) :); have qq606 := (Oom.fuse_pos _ _ _ _ _ _ qq421 rfl rfl rfl false _ qq425 qq605 :);
                                                          (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) qq15 (Oom.dot (Int.ofNat 1) qq13 Oom.dotZ)))) _ (@Oom.Laws.L_leRow qq5 _
                                                             (@Oom.eq_le qq5 _ (@Nat.card_prod _ _))) qq415 qq606 :)
                                                        exact Nat.le_of_not_gt qq608)
    obtain ⟨⟨j, w⟩, lin⟩ := finProdFinEquiv.surjective (q.castLE le)
    have eq := congrFun (e j) w
    simp only [chunks, lin, Fin.val_castLE, dif_pos q.isLt, Fin.eta, pack] at eq
    change m i at p
    simpa [masked, q, p] using eq
  · intro e
    have : g.masked f (m, a) = g.masked f (m, b) := by
      funext i
      simp only [masked]
      split
      · exact e _ ‹_›
      · rfl
    simp [chunks, this]

def words (X : g.Bundle f) (p : Address f) := g.chunks f (X p.2) p.1

def courier (tag : Slot f → Slot f) (S R : g.Bundle f) (a : Map f) :=
  sparse f (g.activeBundle f S) tag (g.words f S) (g.words f R) a

set_option maxHeartbeats 4000000 in
lemma courier_gates :
    Gates (fun p : _ × _ × _ × _ => g.courier f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (f.hop * c.S ^ ⌜50000⌝) := by
  unfold courier
  (suffices q0 : (tally fun (i : Address f) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 4096) * Nat.card (Bit g f) * (OfNat.ofNat (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2)) (Nat.card
     (Bit g f)))) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Slot f → Slot f) × Bundle g f × Bundle g f × Map f) => f.w * i.1.val) (span fun (s : (Slot f → Slot f) × Bundle g f × Bundle g f × Map f) => pop
     (s.2.1 i.2).1)) + (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Address f) => OfNat.ofNat (nat_lit 0) + f.w * c.S ^ shield (OfNat.ofNat (nat_lit 10000))) + ((tally fun (i : Address f) => OfNat.ofNat (nat_lit 0) + f.w * c.S ^ shield
     (OfNat.ofNat (nat_lit 10000))) + OfNat.ofNat (nat_lit 0)))) + Focus.hop f * c.S ^ shield (OfNat.ofNat (nat_lit 20000)) ≤ Focus.hop f * c.S ^ shield (OfNat.ofNat (nat_lit 50000)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q1 := @Finite.of_fintype (Batch c) (Fin.fintype (count c))
      have q2 := @Finite.instProd _ _ q1 (@Finite.of_fintype (Slot f) (Fin.fintype f.b))
      have q5 := fun (q4 : Slot f) => @Finite.of_fintype (Slot f) (Fin.fintype f.b)
      have q6 := @Pi.finite _ _ (@Finite.of_fintype (Slot f) (Fin.fintype f.b)) q5
      have q8 := @Finite.of_fintype (Base.Rung g.toBase) (Fin.fintype g.F.m)
      have q9 := @Finite.instProd _ _ q8 (@Euc.Frame.finite c.k g.F)
      have q10 := @Finite.of_fintype (Fin (spool f)) (Fin.fintype (spool f))
      have q12 := @Pi.finite _ _ (@Finite.instProd _ _ q9 q10) (fun (q11 : Bit g f) => Prop.instFinite)
      have q14 := @Pi.finite _ _ (@Finite.instProd _ _ q9 q10) (fun (q13 : Bit g f) => Bool.instFinite)
      have q15 := fun (q7 : Slot f) => @Finite.instProd _ _ q12 q14
      have q16 := @Pi.finite _ _ (@Finite.of_fintype (Slot f) (Fin.fintype f.b)) q15
      have q18 := @Finite.instProd _ _ q16 (@Pi.finite _ _ q2 (fun (q17 : Address f) => q2))
      have q19 := @Finite.instProd _ _ q6 (@Finite.instProd _ _ q16 q18)
      have q20 := @Cost.own ((Slot f → Slot f) × Bundle g f × Bundle g f × Map f) instBusProd
      have q21 := Cost.fst (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q20)
      have q24 := fun (q3 : Address f) => have q22 := (Cost.map (Cost.fst (Cost.eval q21 q3.2)) (@pop_gates _ (@Finite.instProd _ _ q9 q10)) :); have q23 := (@Cost.const ((Slot f → Slot f) × Bundle g f × Bundle g f × Map f) ℕ instBusNat
        (Deck.own ((Slot f → Slot f) × Bundle g f × Bundle g f × Map f)) (f.w * q3.1.val) :); (@Cost.ltNat _ _ _ _ _ _ q19 q23 q22 :)
      have q25 := @Cost.lam ((Slot f → Slot f) × Bundle g f × Bundle g f × Map f) (Address f) (Deck.own ((Slot f → Slot f) × Bundle g f × Bundle g f × Map f)) q2 (fun i => Prop) _ (fun s i => active (pop (s.2.1 i.2).1) f.w i.1) (fun
        (i : Address f) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 4096) * Nat.card (Bit g f) * (OfNat.ofNat (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2)) (Nat.card (Bit g f)))) + OfNat.ofNat
        (nat_lit 16) * max (span fun (s : (Slot f → Slot f) × Bundle g f × Bundle g f × Map f) => f.w * i.1.val) (span fun (s : (Slot f → Slot f) × Bundle g f × Bundle g f × Map f) => pop (s.2.1 i.2).1)) q24
      have q28 := fun (q26 : Address f) => have q27 := (Cost.map (Cost.eval q21 q26.2) (@chunks_gates c g f qi1) :); (Cost.eval q27 q26.1 :)
      have q32 := fun (q29 : Address f) => have q30 := (Cost.eval (@Cost.fst _ _ _ _ _ _ _ _ (@Cost.snd _ _ _ _ _ _ _ _ (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q20))) q29.2 :); (Cost.eval (Cost.map q30 (@chunks_gates c g f qi1)) q29.1 :)
      have q33 := @Cost.pair _ _ _ _ _ _ _ _ (fun s => words g f s.2.2.1) _ (@Cost.lam _ _ _ q2 _ _ _ _ q32) (@Cost.snd _ _ _ _ _ _ _ _ (@Cost.snd _ _ _ _ _ _ _ _ (@Cost.snd _ _ _ _ _ _ _ (fun s => s) q20)))
      have q34 := @Cost.pair _ _ _ _ _ _ _ _ (fun s => words g f s.2.1) _ (@Cost.lam _ _ _ q2 _ _ _ _ q28) q33
      have q35 := Cost.pair (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q20) q34
      have q36 := @Cost.pair ((Slot f → Slot f) × Bundle g f × Bundle g f × Map f) (tally fun (i : Address f) => OfNat.ofNat (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 4096) * Nat.card (Bit g f) * (OfNat.ofNat
        (nat_lit 1) + Nat.clog (OfNat.ofNat (nat_lit 2)) (Nat.card (Bit g f)))) + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Slot f → Slot f) × Bundle g f × Bundle g f × Map f) => f.w * i.1.val) (span fun
        (s : (Slot f → Slot f) × Bundle g f × Bundle g f × Map f) => pop (s.2.1 i.2).1)) (OfNat.ofNat (nat_lit 0) + ((tally fun (i : Address f) => OfNat.ofNat (nat_lit 0) + f.w * c.S ^ shield (OfNat.ofNat (nat_lit 10000))) + ((tally fun
        (i : Address f) => OfNat.ofNat (nat_lit 0) + f.w * c.S ^ shield (OfNat.ofNat (nat_lit 10000))) + OfNat.ofNat (nat_lit 0))) :) (Address f → Prop) ((Slot f → Slot f) × Words f × Words f × Map f) _ _ (Deck.own
        ((Slot f → Slot f) × Bundle g f × Bundle g f × Map f)) (fun s => activeBundle g f s.2.1) (fun s => (s.1, words g f s.2.1, words g f s.2.2.1, s.2.2.2)) q25 q35
      exact Cost.le (Cost.map q36 (@sparse_gates c f qi1)) q0))
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Focus.hop f * c.S ^ shield 50000
   let q3 := count c
   have q4 := @Finite.instProd _ _ (@Finite.of_fintype (Fin q3) (Fin.fintype q3)) (@Finite.of_fintype (Fin f.b) (Fin.fintype f.b))
   let q5 := g.F.m
   let q6 := Nat.card ((Fin q5 × g.F.Site) × Fin (spool f))
   let q7 := 4096 * q6
   let q8 := Nat.clog 2 q6
   let q9 := 1 + q8
   let q10 := q7 * q9
   let q11 := 0 + q10
   let q12 := 0 + q11
   let q13 := tally fun (i : Fin q3 × Fin f.b) => q12 + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Fin f.b → Fin f.b) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin
     (spool f) → Bool)) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin (spool f) → Bool)) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => f.w * i.1.val) (span fun
     (s : (Fin f.b → Fin f.b) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin (spool f) → Bool)) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin
     (spool f) → Bool)) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => pop (s.2.1 i.2).1)
   let q14 := f.w * c.S ^ shield 10000
   let q15 := 0 + q14
   let q16 := tally fun (i : Fin q3 × Fin f.b) => q15
   let q17 := q16 + 0
   let q18 := q16 + q17
   let q19 := 0 + q18
   let q20 := q13 + q19
   let q21 := Focus.hop f * c.S ^ shield 20000
   let q22 := q20 + q21
   let q24 := 2 ^ f.bits
   let q25 := Oom.dot (Int.ofNat 1) (Oom.V q24) Oom.dotZ
   let q26 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) Oom.dotU q25
   let q28 := Oom.dot (Int.negSucc 0) (Oom.V q24) Oom.dotZ
   have q31 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000105000000000000049999999999999999999999999999999999999999999999999999999999999999999999999999)
   have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 (Oom.V q24) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q33 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000105000000000000049999999999999999999999999999999999999999999999999999999999999999999999999998)
   have q34 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.negSucc 105000000000000049999999999999999999999999999999999999999999999999999999999999999999999999998)
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q33
   have q38 := fun (q23 : Oom.Miss false q26 → False) (q27 : Oom.Miss true (Oom.dot (Int.negSucc 105000000000000049999999999999999999999999999999999999999999999999999999999999999999999999998) Oom.dotU q28) → False) => have q36 := (fun
     (q30 : Oom.Holds false q26) => have q35 := (Oom.fuse_pos _ _ _ _ _ _ q34 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q30 :); (q27 q35 :) :);
     (Oom.pivot _ _ (fun (q29 : Oom.Miss false q26) => q23 q29) q36 :)
   let q40 := Oom.V c.M
   let q41 := Oom.dot (Int.ofNat 1) q40 Oom.dotZ
   let q42 := Oom.dot (Int.negSucc 999999999999999999) Oom.dotU q41
   have q47 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q48 := Oom.fuse_left _ _ _ _ _ _ q47 (Oom.V q24) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q49 := Oom.fuse_cancel _ _ _ _ _ _ q48 q40 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
     (Int.ofNat 0))
   have q50 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
   have q51 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999)
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q50
   have q55 := fun (q39 : Oom.Miss false q42 → False) (q43 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q40 q25)) → False) (q44 : Oom.Miss false q26) => have q53 := (fun
     (q46 : Oom.Holds false q42) => have q52 := (Oom.fuse_pos _ _ _ _ _ _ q51 rfl rfl rfl false _ q44 q46 :); (q43 q52 :) :); (Oom.pivot _ _ (fun (q45 : Oom.Miss false q42) => q39 q45) q53 :)
   have q58 := fun (q56 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q40 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q40 _ _ rfl) q56)
   have q59 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q60 := Oom.fuse_left _ _ _ _ _ _ q59 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q61 := Oom.fuse_cancel _ _ _ _ _ _ q60 q40 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q62 := Oom.fuse_both _ _ _ _ _ _ q61 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
   have q63 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
   have q64 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q63)
   have q65 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q66 := Oom.fuse_cancel _ _ _ _ _ _ q65 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q67 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
   have q68 := Oom.fuse_pos _ _ _ _ _ _ q67 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q64
   have q69 := Oom.fuse_neg _ _ _ _ _ _ q62 rfl rfl rfl false false q68
   let q71 := Oom.V c.R0
   let q72 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q71 (Oom.dot (Int.negSucc 999999999999999999) q40 Oom.dotZ))
   have q77 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q78 := Oom.fuse_left _ _ _ _ _ _ q77 (Oom.V q24) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q79 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
   have q80 := Oom.fuse_right _ _ _ _ _ _ q78 q40 (Int.negSucc 999999999999999999)
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q79
   have q81 := Oom.fuse_cancel _ _ _ _ _ _ q80 q71 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q82 := Oom.fuse_both _ _ _ _ _ _ q81 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q86 := fun (q70 : Oom.Miss false q72 → False) (q73 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q71 q25)) → False) (q74 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q40 q25))) => have q84 := (fun (q76 : Oom.Holds false q72) =>
     have q83 := (Oom.fuse_pos _ _ _ _ _ _ q82 rfl rfl rfl false _ q74 q76 :); (q73 q83 :) :); (Oom.pivot _ _ (fun (q75 : Oom.Miss false q72) => q70 q75) q84 :)
   have q89 := fun (q87 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q71 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.M)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q71 _ _ rfl) q87)
   have q90 := Oom.fuse_right _ _ _ _ _ _ q59 q40 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q91 := Oom.fuse_left _ _ _ _ _ _ q90 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 q71 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q94 := Oom.fuse_cancel _ _ _ _ _ _ q65 q40 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q95 := Oom.fuse_cancel _ _ _ _ _ _ q94 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q97 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.M)) (Oom.dot (Int.negSucc 999999999999999999) q40 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q98 := Oom.fuse_pos _ _ _ _ _ _ q96 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q97
   have q99 := Oom.fuse_neg _ _ _ _ _ _ q93 rfl rfl rfl false false q98
   let q101 := Oom.V c.dS
   let q102 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q101 (Oom.dot (Int.negSucc 999999999999999999999999999999999999) q71 Oom.dotZ))
   have q107 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q108 := Oom.fuse_left _ _ _ _ _ _ q107 (Oom.V q24) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q109 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
   have q110 := Oom.fuse_right _ _ _ _ _ _ q108 q71 (Int.negSucc 999999999999999999999999999999999999)
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q109
   have q111 := Oom.fuse_cancel _ _ _ _ _ _ q110 q101 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q112 := Oom.fuse_both _ _ _ _ _ _ q111 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q116 := fun (q100 : Oom.Miss false q102 → False) (q103 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q101 q25)) → False) (q104 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q71 q25))) => have q114 := (fun (q106 : Oom.Holds false q102) =>
     have q113 := (Oom.fuse_pos _ _ _ _ _ _ q112 rfl rfl rfl false _ q104 q106 :); (q103 q113 :) :); (Oom.pivot _ _ (fun (q105 : Oom.Miss false q102) => q100 q105) q114 :)
   let q118 := Oom.V (shield 1000000000000000000 * c.R)
   have q120 := fun (q117 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q101 (Oom.dot (Int.negSucc 0) q118 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q118 q101 _ _ rfl) q117)
   have q121 := Oom.fuse_right _ _ _ _ _ _ q59 q71 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
   have q122 := Oom.fuse_left _ _ _ _ _ _ q121 q118 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q123 := Oom.fuse_cancel _ _ _ _ _ _ q122 q101 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q125 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
   have q126 := Oom.fuse_right _ _ _ _ _ _ q125 q71 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q127 := Oom.fuse_left _ _ _ _ _ _ q126 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q128 := Oom.fuse_cancel _ _ _ _ _ _ q127 q118 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q132 := fun (q130 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.R0)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q130)
   have q133 := Oom.fuse_right _ _ _ _ _ _ q59 q71 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q134 := Oom.fuse_left _ _ _ _ _ _ q133 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q135 := Oom.fuse_cancel _ _ _ _ _ _ q134 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q136 := Oom.fuse_both _ _ _ _ _ _ q135 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q137 := Oom.fuse_cancel _ _ _ _ _ _ q65 q71 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q138 := Oom.fuse_cancel _ _ _ _ _ _ q137 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q140 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R0)) (Oom.dot (Int.negSucc 999999999999999999) q71 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q141 := Oom.fuse_pos _ _ _ _ _ _ q139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q140
   have q142 := Oom.fuse_neg _ _ _ _ _ _ q136 rfl rfl rfl false false q141
   have q143 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q132 q142)
   have q144 := Oom.fuse_cancel _ _ _ _ _ _ q137 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q146 := Oom.fuse_pos _ _ _ _ _ _ q145 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q143
   have q147 := Oom.fuse_neg _ _ _ _ _ _ q129 rfl rfl rfl false false q146
   have q148 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q118 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q147
   have q149 := Oom.fuse_cancel _ _ _ _ _ _ q65 q71 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
   have q150 := Oom.fuse_cancel _ _ _ _ _ _ q149 q118 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q151 := Oom.fuse_both _ _ _ _ _ _ q150 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q152 := Oom.fuse_pos _ _ _ _ _ _ q151 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q148)
   have q153 := Oom.fuse_neg _ _ _ _ _ _ q124 rfl rfl rfl false false q152
   let q155 := Oom.V c.S
   let q156 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q155 (Oom.dot (Int.negSucc 999999999999999999) q101 Oom.dotZ))
   have q161 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q162 := Oom.fuse_left _ _ _ _ _ _ q161 (Oom.V q24) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q163 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
   have q164 := Oom.fuse_right _ _ _ _ _ _ q162 q101 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q163
   have q165 := Oom.fuse_cancel _ _ _ _ _ _ q164 q155 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q166 := Oom.fuse_both _ _ _ _ _ _ q165 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q170 := fun (q154 : Oom.Miss false q156 → False) (q157 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q155 q25)) → False)
     (q158 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q101 q25))) => have q168 := (fun (q160 : Oom.Holds false q156) =>
     have q167 := (Oom.fuse_pos _ _ _ _ _ _ q166 rfl rfl rfl false _ q158 q160 :); (q157 q167 :) :); (Oom.pivot _ _ (fun (q159 : Oom.Miss false q156) => q154 q159) q168 :)
   have q173 := fun (q171 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q155 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dS)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q155 _ _ rfl) q171)
   have q174 := Oom.fuse_right _ _ _ _ _ _ q59 q101 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q175 := Oom.fuse_left _ _ _ _ _ _ q174 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q176 := Oom.fuse_cancel _ _ _ _ _ _ q175 q155 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q177 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q178 := Oom.fuse_cancel _ _ _ _ _ _ q65 q101 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q179 := Oom.fuse_cancel _ _ _ _ _ _ q178 (Oom.V (shield 1000000000000000000 * c.dS)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q180 := Oom.fuse_both _ _ _ _ _ _ q179 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q181 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dS)) (Oom.dot (Int.negSucc 999999999999999999) q101 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q182 := Oom.fuse_pos _ _ _ _ _ _ q180 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q181
   have q183 := Oom.fuse_neg _ _ _ _ _ _ q177 rfl rfl rfl false false q182
   let q185 := Oom.V c.dp
   let q186 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q185 (Oom.dot (Int.negSucc 999999999999999999) q155 Oom.dotZ))
   have q191 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q192 := Oom.fuse_left _ _ _ _ _ _ q191 (Oom.V q24) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q193 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
   have q194 := Oom.fuse_right _ _ _ _ _ _ q192 q155 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q193
   have q195 := Oom.fuse_cancel _ _ _ _ _ _ q194 q185 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q196 := Oom.fuse_both _ _ _ _ _ _ q195 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q200 := fun (q184 : Oom.Miss false q186 → False) (q187 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999) q185 q25)) → False) (q188 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q155 q25))) => have q198 := (fun (q190 : Oom.Holds false q186) =>
     have q197 := (Oom.fuse_pos _ _ _ _ _ _ q196 rfl rfl rfl false _ q188 q190 :); (q187 q197 :) :); (Oom.pivot _ _ (fun (q189 : Oom.Miss false q186) => q184 q189) q198 :)
   have q203 := fun (q201 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q185 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q185 _ _ rfl) q201)
   have q204 := Oom.fuse_right _ _ _ _ _ _ q59 q155 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q205 := Oom.fuse_left _ _ _ _ _ _ q204 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q206 := Oom.fuse_cancel _ _ _ _ _ _ q205 q185 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q207 := Oom.fuse_both _ _ _ _ _ _ q206 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q208 := Oom.fuse_cancel _ _ _ _ _ _ q65 q155 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q209 := Oom.fuse_cancel _ _ _ _ _ _ q208 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q210 := Oom.fuse_both _ _ _ _ _ _ q209 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q211 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot (Int.negSucc 999999999999999999) q155 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q212 := Oom.fuse_pos _ _ _ _ _ _ q210 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q211
   have q213 := Oom.fuse_neg _ _ _ _ _ _ q207 rfl rfl rfl false false q212
   let q215 := Oom.V c.s
   let q216 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q215 (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999) q185 Oom.dotZ))
   have q221 := Oom.fuse_left _ _ _ _ _ _ q65 (Oom.V q24) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q222 := Oom.fuse_right _ _ _ _ _ _ q221 q185 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
   have q223 := Oom.fuse_cancel _ _ _ _ _ _ q222 q215 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q224 := Oom.fuse_both _ _ _ _ _ _ q223 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q228 := fun (q214 : Oom.Miss false q216 → False) (q217 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q215 q25)) → False) (q218 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999) q185 q25))) => have q226 := (fun (q220 : Oom.Holds false q216) => have q225 := (Oom.fuse_pos _ _ _ _ _ _ q224 rfl rfl rfl false _ q218 q220 :); (q217 q225 :) :);
     (Oom.pivot _ _ (fun (q219 : Oom.Miss false q216) => q214 q219) q226 :)
   let q230 := Oom.V (shield 1000000000000000000 * c.dT)
   have q232 := fun (q229 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q215 (Oom.dot (Int.negSucc 0) q230 Oom.dotZ)))) => Oom.Laws.V_le _ _ (s_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q230 q215 _ _ rfl) q229)
   have q233 := Oom.fuse_right _ _ _ _ _ _ q59 q185 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
   have q234 := Oom.fuse_left _ _ _ _ _ _ q233 q230 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q235 := Oom.fuse_cancel _ _ _ _ _ _ q234 q215 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q236 := Oom.fuse_both _ _ _ _ _ _ q235 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q237 := Oom.fuse_right _ _ _ _ _ _ q125 q185 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
   have q238 := Oom.fuse_left _ _ _ _ _ _ q237 (Oom.V c.dT) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
   have q239 := Oom.fuse_cancel _ _ _ _ _ _ q238 q230 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q240 := Oom.fuse_both _ _ _ _ _ _ q239 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q242 := Oom.V (shield 1000000000000000000 * c.dJ)
   have q244 := fun (q241 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dT) (Oom.dot (Int.negSucc 0) q242 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q242 _ _ _ rfl) q241)
   have q245 := Oom.fuse_right _ _ _ _ _ _ q59 q185 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
   have q246 := Oom.fuse_left _ _ _ _ _ _ q245 q242 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q247 := Oom.fuse_cancel _ _ _ _ _ _ q246 (Oom.V c.dT) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q249 := Oom.fuse_right _ _ _ _ _ _ q125 q185 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q250 := Oom.fuse_left _ _ _ _ _ _ q249 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q251 := Oom.fuse_cancel _ _ _ _ _ _ q250 q242 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q252 := Oom.fuse_both _ _ _ _ _ _ q251 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q255 := fun (q253 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q253)
   have q256 := Oom.fuse_right _ _ _ _ _ _ q59 q185 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q257 := Oom.fuse_left _ _ _ _ _ _ q256 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q258 := Oom.fuse_cancel _ _ _ _ _ _ q257 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q259 := Oom.fuse_both _ _ _ _ _ _ q258 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q260 := Oom.fuse_cancel _ _ _ _ _ _ q65 q185 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q261 := Oom.fuse_cancel _ _ _ _ _ _ q260 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q263 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot (Int.negSucc 999999999999999999) q185 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q264 := Oom.fuse_pos _ _ _ _ _ _ q262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q263
   have q265 := Oom.fuse_neg _ _ _ _ _ _ q259 rfl rfl rfl false false q264
   have q266 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q255 q265)
   have q267 := Oom.fuse_cancel _ _ _ _ _ _ q260 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q268 := Oom.fuse_both _ _ _ _ _ _ q267 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q269 := Oom.fuse_pos _ _ _ _ _ _ q268 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q266
   have q270 := Oom.fuse_neg _ _ _ _ _ _ q252 rfl rfl rfl false false q269
   have q271 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q242 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q270
   have q272 := Oom.fuse_cancel _ _ _ _ _ _ q65 q185 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
   have q273 := Oom.fuse_cancel _ _ _ _ _ _ q272 q242 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q274 := Oom.fuse_both _ _ _ _ _ _ q273 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q275 := Oom.fuse_pos _ _ _ _ _ _ q274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q271)
   have q276 := Oom.fuse_neg _ _ _ _ _ _ q248 rfl rfl rfl false false q275
   have q277 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q244 q276)
   have q278 := Oom.fuse_cancel _ _ _ _ _ _ q272 (Oom.V c.dT) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q279 := Oom.fuse_both _ _ _ _ _ _ q278 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q280 := Oom.fuse_pos _ _ _ _ _ _ q279 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q277
   have q281 := Oom.fuse_neg _ _ _ _ _ _ q240 rfl rfl rfl false false q280
   have q282 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q230 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dT) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q281
   have q283 := Oom.fuse_cancel _ _ _ _ _ _ q65 q185 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
   have q284 := Oom.fuse_cancel _ _ _ _ _ _ q283 q230 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q285 := Oom.fuse_both _ _ _ _ _ _ q284 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q286 := Oom.fuse_pos _ _ _ _ _ _ q285 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q282)
   have q287 := Oom.fuse_neg _ _ _ _ _ _ q236 rfl rfl rfl false false q286
   let q289 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V f.d) (Oom.dot (Int.negSucc 0) q215 Oom.dotZ))
   have q294 := Oom.fuse_right _ _ _ _ _ _ q221 q215 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q295 := Oom.fuse_cancel _ _ _ _ _ _ q294 (Oom.V f.d) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q296 := Oom.fuse_both _ _ _ _ _ _ q295 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q300 := fun (q288 : Oom.Miss false q289 → False) (q290 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V f.d) q25)) → False) (q291 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q215 q25))) => have q298 := (fun (q293 : Oom.Holds false q289) => have q297 := (Oom.fuse_pos _ _ _ _ _ _ q296 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q291 q293 :); (q290 q297 :) :);
     (Oom.pivot _ _ (fun (q292 : Oom.Miss false q289) => q288 q292) q298 :)
   have q303 := fun (q301 : Oom.Miss false q289) => Oom.Laws.V_le _ _ (@Focus.d_low c f) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q215 _ _ _ rfl) q301)
   have q304 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (@Focus.binary c f))
   have q305 := Oom.combine _ _ _ q228 (Oom.FM.Forward.lift1 _ _ q232 q287) (Oom.combine _ _ _ q300 q303 q304)
   have q306 := Oom.combine _ _ _ q200 (Oom.FM.Forward.lift1 _ _ q203 q213) q305
   have q307 := Oom.combine _ _ _ q170 (Oom.FM.Forward.lift1 _ _ q173 q183) q306
   have q308 := Oom.combine _ _ _ q116 (Oom.FM.Forward.lift1 _ _ q120 q153) q307
   have q309 := Oom.combine _ _ _ q86 (Oom.FM.Forward.lift1 _ _ q89 q99) q308
   have q310 := Oom.combine _ _ _ q55 (Oom.FM.Forward.lift1 _ _ q58 q69) q309
   have q316 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 15624999999999999999999999999999999984375000000000000) (Int.ofNat 15624999999999999999999999999999999984375000000000000000000000000000001)
   have q317 := Oom.fuse_cancel _ _ _ _ _ _ q316 q40 (Int.negSucc 15624999999999999999999999999999999984374999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q318 := @Eq.refl ℤ (Int.negSucc 15624999999999999999999999999999999984375000000000000000000000000000000)
   have q319 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q318
   have q321 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 30000000000000000000000000000000000000000000000000000000000) (Int.ofNat 29999999999999999999999999999999999999999999999999999999999999999999999999999)
   have q322 := Oom.fuse_cancel _ _ _ _ _ _ q321 q40 (Int.negSucc 29999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q323 := @Eq.refl ℤ (Int.negSucc 29999999999999999999999999999999999999999999999999999999999999999999999999998)
   have q324 := Oom.fuse_both _ _ _ _ _ _ q322 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q323
   have q326 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 39999999999999999999999999999999999980000000000000000000000) (Int.ofNat 39999999999999999999999999999999999979999999999999999999999999999999999999997)
   have q327 := Oom.fuse_cancel _ _ _ _ _ _ q326 q40 (Int.negSucc 39999999999999999999999999999999999979999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q328 := @Eq.refl ℤ (Int.negSucc 39999999999999999999999999999999999979999999999999999999999999999999999999996)
   have q329 := Oom.fuse_both _ _ _ _ _ _ q327 Oom.dotU (Int.ofNat 3) (Int.negSucc 999999999999999999) (Int.negSucc 0) q328
   have q331 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000050000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q332 := Oom.fuse_left _ _ _ _ _ _ q331 (Oom.V q24) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q333 := Oom.fuse_cancel _ _ _ _ _ _ q332 q40 (Int.negSucc 105000000000000049999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q334 := @Eq.refl ℤ (Int.negSucc 105000000000000049999999999999999999999999999999999999999999999999999999999999999999999999998)
   have q335 := Oom.fuse_both _ _ _ _ _ _ q333 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000049999999999999999999999999999999999999999999999999999999999999999999999999998) q334
   have q337 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 13125000000000006249999999999999999999999999999999997500000000000000000000) (Int.ofNat 13125000000000006249999999999999999999999999999999997499999999999999999999999999999999999999)
   have q338 := Oom.fuse_cancel _ _ _ _ _ _ q337 q40 (Int.negSucc 13125000000000006249999999999999999999999999999999997499999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q339 := @Eq.refl ℤ (Int.negSucc 13125000000000006249999999999999999999999999999999997499999999999999999999999999999999999998)
   have q340 := Oom.fuse_both _ _ _ _ _ _ q338 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q339
   have q342 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000049998999999999999999999999999999999979999999999999999999999) (Int.ofNat 105000000000000049998999999999999999999999999999999979999999999999999999998999999999999999975)
   have q343 := Oom.fuse_cancel _ _ _ _ _ _ q342 q40 (Int.negSucc 105000000000000049998999999999999999999999999999999979999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q344 := @Eq.refl ℤ (Int.negSucc 105000000000000049998999999999999999999999999999999979999999999999999999998999999999999999974)
   have q345 := Oom.fuse_both _ _ _ _ _ _ q343 Oom.dotU (Int.ofNat 25) (Int.negSucc 999999999999999999) (Int.negSucc 0) q344
   have q347 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 13125000000000006249999999999999999999999999999999997499875000000000000000) (Int.ofNat 13125000000000006249999999999999999999999999999999997499874999999999999999999999999999999997)
   have q348 := Oom.fuse_cancel _ _ _ _ _ _ q347 q40 (Int.negSucc 13125000000000006249999999999999999999999999999999997499874999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q349 := @Eq.refl ℤ (Int.negSucc 13125000000000006249999999999999999999999999999999997499874999999999999999999999999999999996)
   have q350 := Oom.fuse_both _ _ _ _ _ _ q348 Oom.dotU (Int.ofNat 3) (Int.negSucc 999999999999999999) (Int.negSucc 0) q349
   have q352 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 3124999999999999999999999999999999998687375000000000000000) (Int.ofNat 3124999999999999999999999999999999998687374999999999999999999999999999999999)
   have q353 := Oom.fuse_cancel _ _ _ _ _ _ q352 q40 (Int.negSucc 3124999999999999999999999999999999998687374999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q354 := @Eq.refl ℤ (Int.negSucc 3124999999999999999999999999999999998687374999999999999999999999999999999998)
   have q355 := Oom.fuse_both _ _ _ _ _ _ q353 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q354
   have q357 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4545363636363636363636363636363636361727090909090909090909) (Int.ofNat 4545363636363636363636363636363636361727090909090909090908999999999999999997)
   have q358 := Oom.fuse_cancel _ _ _ _ _ _ q357 q40 (Int.negSucc 4545363636363636363636363636363636361727090909090909090908) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q359 := @Eq.refl ℤ (Int.negSucc 4545363636363636363636363636363636361727090909090909090908999999999999999996)
   have q360 := Oom.fuse_both _ _ _ _ _ _ q358 Oom.dotU (Int.ofNat 3) (Int.negSucc 999999999999999999) (Int.negSucc 0) q359
   have q365 := fun (q311 : Oom.Miss false q42 → False) (q312 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 15624999999999999999999999999999999984374999999999999) q40 Oom.dotZ)) → Oom.Miss true (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 29999999999999999999999999999999999999999999999999999999999) q40 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.negSucc 39999999999999999999999999999999999979999999999999999999999) q40 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000049999999999999999999999999999999999999999999999999999999999) q40 q28)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 13125000000000006249999999999999999999999999999999997499999999999999999999) q40 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000049998999999999999999999999999999999979999999999999999999998) q40 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.negSucc 13125000000000006249999999999999999999999999999999997499874999999999999999) q40 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 3124999999999999999999999999999999998687374999999999999999) q40 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.negSucc 4545363636363636363636363636363636361727090909090909090908) q40 Oom.dotZ)) → False) (q313 : Oom.Miss true (Oom.dot
     (Int.negSucc 105000000000000049999999999999999999999999999999999999999999999999999999999999999999999999998) Oom.dotU q28)) => have q363 := (fun (q315 : Oom.Holds false q42) => have q320 := (Oom.fuse_pos _ _ _ _ _ _ q319
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q315 :); have q325 := (Oom.fuse_pos _ _ _ _ _ _ q324 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _
     (Oom.miss_neg true (Int.negSucc 0) rfl) q315 :); have q330 := (Oom.fuse_pos _ _ _ _ _ _ q329 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q315 :);
     have q336 := (Oom.fuse_pos _ _ _ _ _ _ q335 rfl rfl rfl true _ q313 q315 :); have q341 := (Oom.fuse_pos _ _ _ _ _ _ q340 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q315 :); have q346 := (Oom.fuse_pos _ _ _ _ _ _ q345 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q315 :);
     have q351 := (Oom.fuse_pos _ _ _ _ _ _ q350 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q315 :); have q356 := (Oom.fuse_pos _ _ _ _ _ _ q355 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q315 :); have q361 := (Oom.fuse_pos _ _ _ _ _ _ q360 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q315 :); (q312 q320 q325 q330 q336 q341 q346 q351 q356 q361 :) :); (Oom.pivot _ _ (fun (q314 : Oom.Miss false q42) => q311 q314) q363 :)
   have q379 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999999999999999999999) (Int.ofNat 64)
   have q380 := Oom.fuse_right _ _ _ _ _ _ q379 q40 (Int.negSucc 999999999999999999) (Int.negSucc 15624999999999999999999999999999999984374999999999999) rfl
   have q381 := Oom.fuse_cancel _ _ _ _ _ _ q380 q71 (Int.negSucc 999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q382 := Oom.fuse_both _ _ _ _ _ _ q381 Oom.dotU (Int.negSucc 63) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 63))
   have q384 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 30000000000000000000000000000000000000000) (Int.ofNat 1)
   have q385 := Oom.fuse_right _ _ _ _ _ _ q384 q40 (Int.negSucc 999999999999999999) (Int.negSucc 29999999999999999999999999999999999999999999999999999999999) rfl
   have q386 := Oom.fuse_cancel _ _ _ _ _ _ q385 q71 (Int.negSucc 29999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q387 := Oom.fuse_both _ _ _ _ _ _ q386 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q389 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 39999999999999999999999999999999999980000) (Int.ofNat 1)
   have q390 := Oom.fuse_right _ _ _ _ _ _ q389 q40 (Int.negSucc 999999999999999999) (Int.negSucc 39999999999999999999999999999999999979999999999999999999999) rfl
   have q391 := Oom.fuse_cancel _ _ _ _ _ _ q390 q71 (Int.negSucc 39999999999999999999999999999999999979999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q392 := Oom.fuse_both _ _ _ _ _ _ q391 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q394 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000050000000000000000000000000000000000000000) (Int.ofNat 1)
   have q395 := Oom.fuse_left _ _ _ _ _ _ q394 (Oom.V q24) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q396 := @Eq.refl ℤ (Int.negSucc 105000000000000049999999999999999999999999999999999999999999999999999999999)
   have q397 := Oom.fuse_right _ _ _ _ _ _ q395 q40 (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000049999999999999999999999999999999999999999999999999999999999) q396
   have q398 := Oom.fuse_cancel _ _ _ _ _ _ q397 q71 (Int.negSucc 105000000000000049999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q399 := Oom.fuse_both _ _ _ _ _ _ q398 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q401 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 13125000000000006249999999999999999999999999999999997500) (Int.ofNat 1)
   have q402 := @Eq.refl ℤ (Int.negSucc 13125000000000006249999999999999999999999999999999997499999999999999999999)
   have q403 := Oom.fuse_right _ _ _ _ _ _ q401 q40 (Int.negSucc 999999999999999999) (Int.negSucc 13125000000000006249999999999999999999999999999999997499999999999999999999) q402
   have q404 := Oom.fuse_cancel _ _ _ _ _ _ q403 q71 (Int.negSucc 13125000000000006249999999999999999999999999999999997499) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q405 := Oom.fuse_both _ _ _ _ _ _ q404 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q407 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000049998999999999999999999999999999999980000) (Int.ofNat 1)
   have q408 := @Eq.refl ℤ (Int.negSucc 105000000000000049998999999999999999999999999999999979999999999999999999998)
   have q409 := Oom.fuse_both _ _ _ _ _ _ q407 q40 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000049998999999999999999999999999999999979999999999999999999998) q408
   have q410 := Oom.fuse_cancel _ _ _ _ _ _ q409 q71 (Int.negSucc 105000000000000049998999999999999999999999999999999979999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q411 := Oom.fuse_both _ _ _ _ _ _ q410 Oom.dotU (Int.ofNat 25) (Int.ofNat 0) (Int.ofNat 25) (@Eq.refl ℤ (Int.ofNat 25))
   have q413 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000049999999999999999999999999999999999979999) (Int.ofNat 8)
   have q414 := @Eq.refl ℤ (Int.negSucc 105000000000000049999999999999999999999999999999999979998999999999999999999)
   have q415 := Oom.fuse_right _ _ _ _ _ _ q413 q40 (Int.negSucc 999999999999999999) (Int.negSucc 13125000000000006249999999999999999999999999999999997499874999999999999999) q414
   have q416 := Oom.fuse_cancel _ _ _ _ _ _ q415 q71 (Int.negSucc 105000000000000049999999999999999999999999999999999979998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q417 := Oom.fuse_both _ _ _ _ _ _ q416 Oom.dotU (Int.ofNat 24) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 24))
   have q419 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 24999999999999999999999999999999999989499) (Int.ofNat 8)
   have q420 := Oom.fuse_right _ _ _ _ _ _ q419 q40 (Int.negSucc 999999999999999999) (Int.negSucc 3124999999999999999999999999999999998687374999999999999999) rfl
   have q421 := Oom.fuse_cancel _ _ _ _ _ _ q420 q71 (Int.negSucc 24999999999999999999999999999999999989498) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q422 := Oom.fuse_both _ _ _ _ _ _ q421 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 8))
   have q424 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 49998999999999999999999999999999999978998) (Int.ofNat 11)
   have q425 := Oom.fuse_both _ _ _ _ _ _ q424 q40 (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 4545363636363636363636363636363636361727090909090909090908) rfl
   have q426 := Oom.fuse_cancel _ _ _ _ _ _ q425 q71 (Int.negSucc 49998999999999999999999999999999999978997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q427 := Oom.fuse_both _ _ _ _ _ _ q426 Oom.dotU (Int.ofNat 33) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 33))
   have q432 := fun (q366 : Oom.Miss false q72 → False) (q367 : Oom.Miss true (Oom.dot (Int.negSucc 63) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999998) q71 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU
     (Oom.dot (Int.negSucc 29999999999999999999999999999999999999999) q71 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 39999999999999999999999999999999999979999) q71 Oom.dotZ)) → Oom.Miss true (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 105000000000000049999999999999999999999999999999999999999) q71 q28)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 13125000000000006249999999999999999999999999999999997499) q71 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000049998999999999999999999999999999999979999) q71 q41)) → Oom.Miss true (Oom.dot (Int.ofNat 24) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000049999999999999999999999999999999999979998) q71 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 24999999999999999999999999999999999989498) q71 Oom.dotZ)) → Oom.Miss true
     (Oom.dot (Int.ofNat 33) Oom.dotU (Oom.dot (Int.negSucc 49998999999999999999999999999999999978997) q71 q41)) → False) (q368 : Oom.Miss true (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 15624999999999999999999999999999999984374999999999999) q40 Oom.dotZ))) (q369 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 29999999999999999999999999999999999999999999999999999999999) q40 Oom.dotZ))) (q370 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.negSucc 39999999999999999999999999999999999979999999999999999999999) q40 Oom.dotZ))) (q371 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000049999999999999999999999999999999999999999999999999999999999) q40 q28))) (q372 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 13125000000000006249999999999999999999999999999999997499999999999999999999) q40 Oom.dotZ))) (q373 : Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000049998999999999999999999999999999999979999999999999999999998) q40 Oom.dotZ))) (q374 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.negSucc 13125000000000006249999999999999999999999999999999997499874999999999999999) q40 Oom.dotZ))) (q375 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 3124999999999999999999999999999999998687374999999999999999) q40 Oom.dotZ))) (q376 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.negSucc 4545363636363636363636363636363636361727090909090909090908) q40 Oom.dotZ))) => have q430 := (fun (q378 : Oom.Holds false q72) => have q383 := (Oom.fuse_pos _ _ _ _ _ _ q382 rfl rfl rfl true _ q368 q378 :);
     have q388 := (Oom.fuse_pos _ _ _ _ _ _ q387 rfl rfl rfl true _ q369 q378 :); have q393 := (Oom.fuse_pos _ _ _ _ _ _ q392 rfl rfl rfl true _ q370 q378 :); have q400 := (Oom.fuse_pos _ _ _ _ _ _ q399 rfl rfl rfl true _ q371 q378 :);
     have q406 := (Oom.fuse_pos _ _ _ _ _ _ q405 rfl rfl rfl true _ q372 q378 :); have q412 := (Oom.fuse_pos _ _ _ _ _ _ q411 rfl rfl rfl true _ q373 q378 :); have q418 := (Oom.fuse_pos _ _ _ _ _ _ q417 rfl rfl rfl true _ q374 q378 :);
     have q423 := (Oom.fuse_pos _ _ _ _ _ _ q422 rfl rfl rfl true _ q375 q378 :); have q428 := (Oom.fuse_pos _ _ _ _ _ _ q427 rfl rfl rfl true _ q376 q378 :); (q367 q383 q388 q393 q400 q406 q412 q418 q423 q428 :) :);
     (Oom.pivot _ _ (fun (q377 : Oom.Miss false q72) => q366 q377) q430 :)
   let q435 := Oom.dot (Int.negSucc 0) q101 (Oom.dot (Int.ofNat 1) q71 Oom.dotZ)
   let q436 := Oom.dot (Int.negSucc 63) Oom.dotU q435
   let q437 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 29999) q101 Oom.dotZ)
   let q438 := Oom.dot (Int.ofNat 20000) q71 Oom.dotZ
   let q439 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 39999) q101 q438)
   let q440 := Oom.dot (Int.ofNat 20000) q71 q41
   let q441 := Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 24999) q101 (Oom.dot (Int.ofNat 10501) q71 Oom.dotZ))
   let q442 := Oom.dot (Int.ofNat 33) Oom.dotU (Oom.dot (Int.negSucc 49998) q101 (Oom.dot (Int.ofNat 21002) q71 q41))
   have q454 := Oom.fuse_both _ _ _ _ _ _ q65 q71 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999998) rfl
   have q455 := Oom.fuse_cancel _ _ _ _ _ _ q454 q101 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q456 := Oom.fuse_both _ _ _ _ _ _ q455 Oom.dotU (Int.negSucc 63) (Int.ofNat 0) (Int.negSucc 63) (@Eq.refl ℤ (Int.negSucc 63))
   have q458 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 30000) (Int.ofNat 1)
   have q459 := Oom.fuse_right _ _ _ _ _ _ q458 q71 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 29999999999999999999999999999999999999999) rfl
   have q460 := Oom.fuse_cancel _ _ _ _ _ _ q459 q101 (Int.negSucc 29999) (Int.ofNat 1) rfl
   have q461 := Oom.fuse_both _ _ _ _ _ _ q460 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q463 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 40000) (Int.ofNat 1)
   have q464 := Oom.fuse_both _ _ _ _ _ _ q463 q71 (Int.ofNat 20000) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 39999999999999999999999999999999999979999) rfl
   have q465 := Oom.fuse_cancel _ _ _ _ _ _ q464 q101 (Int.negSucc 39999) (Int.ofNat 1) rfl
   have q466 := Oom.fuse_both _ _ _ _ _ _ q465 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q468 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000050000) (Int.ofNat 1)
   have q469 := Oom.fuse_left _ _ _ _ _ _ q468 (Oom.V q24) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q470 := Oom.fuse_right _ _ _ _ _ _ q469 q71 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 105000000000000049999999999999999999999999999999999999999) rfl
   have q471 := Oom.fuse_cancel _ _ _ _ _ _ q470 q101 (Int.negSucc 105000000000000049999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q472 := Oom.fuse_both _ _ _ _ _ _ q471 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q474 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 13125000000000006250) (Int.ofNat 1)
   have q475 := Oom.fuse_both _ _ _ _ _ _ q474 q71 (Int.ofNat 2500) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 13125000000000006249999999999999999999999999999999997499) rfl
   have q476 := Oom.fuse_cancel _ _ _ _ _ _ q475 q101 (Int.negSucc 13125000000000006249) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q477 := Oom.fuse_both _ _ _ _ _ _ q476 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q479 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000049999) (Int.ofNat 1)
   have q480 := Oom.fuse_left _ _ _ _ _ _ q479 q40 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q481 := Oom.fuse_both _ _ _ _ _ _ q480 q71 (Int.ofNat 20000) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 105000000000000049998999999999999999999999999999999979999) rfl
   have q482 := Oom.fuse_cancel _ _ _ _ _ _ q481 q101 (Int.negSucc 105000000000000049998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q483 := Oom.fuse_both _ _ _ _ _ _ q482 Oom.dotU (Int.ofNat 25) (Int.ofNat 0) (Int.ofNat 25) rfl
   have q485 := Oom.fuse_both _ _ _ _ _ _ q468 q71 (Int.ofNat 20001) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 105000000000000049999999999999999999999999999999999979998) rfl
   have q486 := Oom.fuse_cancel _ _ _ _ _ _ q485 q101 (Int.negSucc 105000000000000049999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q487 := Oom.fuse_both _ _ _ _ _ _ q486 Oom.dotU (Int.ofNat 24) (Int.ofNat 0) (Int.ofNat 24) (@Eq.refl ℤ (Int.ofNat 24))
   have q489 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 25000) (Int.ofNat 1)
   have q490 := Oom.fuse_both _ _ _ _ _ _ q489 q71 (Int.ofNat 10501) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 24999999999999999999999999999999999989498) rfl
   have q491 := Oom.fuse_cancel _ _ _ _ _ _ q490 q101 (Int.negSucc 24999) (Int.ofNat 1) rfl
   have q492 := Oom.fuse_both _ _ _ _ _ _ q491 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
   have q494 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 49999) (Int.ofNat 1)
   have q495 := Oom.fuse_left _ _ _ _ _ _ q494 q40 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q496 := Oom.fuse_both _ _ _ _ _ _ q495 q71 (Int.ofNat 21002) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 49998999999999999999999999999999999978997) rfl
   have q497 := Oom.fuse_cancel _ _ _ _ _ _ q496 q101 (Int.negSucc 49998) (Int.ofNat 1) rfl
   have q498 := Oom.fuse_both _ _ _ _ _ _ q497 Oom.dotU (Int.ofNat 33) (Int.ofNat 0) (Int.ofNat 33) rfl
   have q503 := fun (q433 : Oom.Miss false q102 → False) (q434 : Oom.Miss true q436 → Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000049999) q101 q28)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 13125000000000006249) q101 (Oom.dot (Int.ofNat 2500) q71 Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU
     (Oom.dot (Int.negSucc 105000000000000049998) q101 q440)) → Oom.Miss true (Oom.dot (Int.ofNat 24) Oom.dotU (Oom.dot (Int.negSucc 105000000000000049999) q101 (Oom.dot
     (Int.ofNat 20001) q71 Oom.dotZ))) → Oom.Miss true q441 → Oom.Miss true q442 → False) (q443 : Oom.Miss true (Oom.dot (Int.negSucc 63) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999998) q71 Oom.dotZ)))
     (q444 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 29999999999999999999999999999999999999999) q71 Oom.dotZ))) (q445 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.negSucc 39999999999999999999999999999999999979999) q71 Oom.dotZ))) (q446 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 105000000000000049999999999999999999999999999999999999999) q71 q28)))
     (q447 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 13125000000000006249999999999999999999999999999999997499) q71 Oom.dotZ))) (q448 : Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000049998999999999999999999999999999999979999) q71 q41))) (q449 : Oom.Miss true (Oom.dot (Int.ofNat 24) Oom.dotU (Oom.dot (Int.negSucc 105000000000000049999999999999999999999999999999999979998) q71 Oom.dotZ)))
     (q450 : Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 24999999999999999999999999999999999989498) q71 Oom.dotZ))) (q451 : Oom.Miss true (Oom.dot (Int.ofNat 33) Oom.dotU (Oom.dot
     (Int.negSucc 49998999999999999999999999999999999978997) q71 q41))) => have q501 := (fun (q453 : Oom.Holds false q102) => have q457 := (Oom.fuse_pos _ _ _ _ _ _ q456 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q443 q453 :); have q462 := (Oom.fuse_pos _ _ _ _ _ _ q461 rfl rfl rfl true _ q444 q453 :); have q467 := (Oom.fuse_pos _ _ _ _ _ _ q466 rfl rfl rfl true _ q445 q453 :);
     have q473 := (Oom.fuse_pos _ _ _ _ _ _ q472 rfl rfl rfl true _ q446 q453 :); have q478 := (Oom.fuse_pos _ _ _ _ _ _ q477 rfl rfl rfl true _ q447 q453 :); have q484 := (Oom.fuse_pos _ _ _ _ _ _ q483 rfl rfl rfl true _ q448 q453 :);
     have q488 := (Oom.fuse_pos _ _ _ _ _ _ q487 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q449 q453 :); have q493 := (Oom.fuse_pos _ _ _ _ _ _ q492 rfl rfl rfl true _ q450 q453 :);
     have q499 := (Oom.fuse_pos _ _ _ _ _ _ q498 rfl rfl rfl true _ q451 q453 :); (q434 q457 q462 q467 q473 q478 q484 q488 q493 q499 :) :); (Oom.pivot _ _ (fun (q452 : Oom.Miss false q102) => q433 q452) q501 :)
   let q506 := Oom.dot (Int.negSucc 49999) q101 q28
   let q507 := Oom.dot (Int.negSucc 49999) q101 q438
   let q508 := Oom.dot (Int.negSucc 49998) q101 q440
   let q509 := Oom.dot (Int.negSucc 49999) q101 (Oom.dot (Int.ofNat 20001) q71 Oom.dotZ)
   have q521 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105) (Int.ofNat 1)
   have q522 := Oom.fuse_left _ _ _ _ _ _ q521 (Oom.V q24) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q523 := Oom.fuse_both _ _ _ _ _ _ q522 q101 (Int.negSucc 49999) (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000049999) rfl
   have q524 := Oom.fuse_cancel _ _ _ _ _ _ q523 q155 (Int.negSucc 104) (Int.ofNat 1) rfl
   have q525 := Oom.fuse_both _ _ _ _ _ _ q524 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q527 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105) (Int.ofNat 8)
   have q528 := Oom.fuse_left _ _ _ _ _ _ q527 q71 (Int.ofNat 20000) (Int.ofNat 2500) rfl
   have q529 := Oom.fuse_both _ _ _ _ _ _ q528 q101 (Int.negSucc 49999) (Int.negSucc 999999999999999999) (Int.negSucc 13125000000000006249) rfl
   have q530 := Oom.fuse_cancel _ _ _ _ _ _ q529 q155 (Int.negSucc 104) (Int.ofNat 1) rfl
   have q531 := Oom.fuse_both _ _ _ _ _ _ q530 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q533 := Oom.fuse_left _ _ _ _ _ _ q521 q40 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q534 := Oom.fuse_left _ _ _ _ _ _ q533 q71 (Int.ofNat 20000) (Int.ofNat 20000) rfl
   have q535 := Oom.fuse_both _ _ _ _ _ _ q534 q101 (Int.negSucc 49998) (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000049998) rfl
   have q536 := Oom.fuse_cancel _ _ _ _ _ _ q535 q155 (Int.negSucc 104) (Int.ofNat 1) rfl
   have q537 := Oom.fuse_both _ _ _ _ _ _ q536 Oom.dotU (Int.ofNat 25) (Int.ofNat 0) (Int.ofNat 25) rfl
   have q539 := Oom.fuse_left _ _ _ _ _ _ q521 q71 (Int.ofNat 20001) (Int.ofNat 20001) rfl
   have q540 := Oom.fuse_both _ _ _ _ _ _ q539 q101 (Int.negSucc 49999) (Int.negSucc 999999999999999999) (Int.negSucc 105000000000000049999) rfl
   have q541 := Oom.fuse_cancel _ _ _ _ _ _ q540 q155 (Int.negSucc 104) (Int.ofNat 1) rfl
   have q542 := Oom.fuse_both _ _ _ _ _ _ q541 Oom.dotU (Int.ofNat 24) (Int.ofNat 0) (Int.ofNat 24) (@Eq.refl ℤ (Int.ofNat 24))
   have q547 := fun (q504 : Oom.Miss false q156 → False) (q505 : Oom.Miss true q436 → Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 104) q155 q506)) → Oom.Miss true (Oom.dot
     (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 104) q155 q507)) → Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot (Int.negSucc 104) q155 q508)) → Oom.Miss true (Oom.dot (Int.ofNat 24) Oom.dotU (Oom.dot
     (Int.negSucc 104) q155 q509)) → Oom.Miss true q441 → Oom.Miss true q442 → False) (q510 : Oom.Miss true q436) (q511 : Oom.Miss true q437) (q512 : Oom.Miss true q439) (q513 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000049999) q101 q28))) (q514 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 13125000000000006249) q101 (Oom.dot (Int.ofNat 2500) q71 Oom.dotZ)))) (q515 : Oom.Miss true (Oom.dot
     (Int.ofNat 25) Oom.dotU (Oom.dot (Int.negSucc 105000000000000049998) q101 q440))) (q516 : Oom.Miss true (Oom.dot (Int.ofNat 24) Oom.dotU (Oom.dot (Int.negSucc 105000000000000049999) q101 (Oom.dot (Int.ofNat 20001) q71 Oom.dotZ))))
     (q517 : Oom.Miss true q441) (q518 : Oom.Miss true q442) => have q545 := (fun (q520 : Oom.Holds false q156) => have q526 := (Oom.fuse_pos _ _ _ _ _ _ q525 rfl rfl rfl true _ q513 q520 :);
     have q532 := (Oom.fuse_pos _ _ _ _ _ _ q531 rfl rfl rfl true _ q514 q520 :); have q538 := (Oom.fuse_pos _ _ _ _ _ _ q537 rfl rfl rfl true _ q515 q520 :); have q543 := (Oom.fuse_pos _ _ _ _ _ _ q542 rfl rfl rfl true _ q516 q520 :);
     (q505 q510 q511 q512 q526 q532 q538 q543 q517 q518 :) :); (Oom.pivot _ _ (fun (q519 : Oom.Miss false q156) => q504 q519) q545 :)
   let q549 := Oom.V f.bits
   let q550 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q549 (Oom.dot (Int.negSucc 0) q155 Oom.dotZ))
   let q552 := Oom.dot (Int.negSucc 0) q549 (Oom.dot (Int.negSucc 103) q155 q506)
   let q553 := Oom.dot (Int.ofNat 1) Oom.dotU q552
   let q554 := Oom.dot (Int.negSucc 0) q549 (Oom.dot (Int.negSucc 103) q155 q507)
   let q555 := Oom.dot (Int.ofNat 8) Oom.dotU q554
   let q556 := Oom.dot (Int.ofNat 24) Oom.dotU (Oom.dot (Int.negSucc 0) q549 (Oom.dot (Int.negSucc 103) q155 q509))
   have q568 := Oom.fuse_left _ _ _ _ _ _ q65 (Oom.V q24) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q569 := Oom.fuse_left _ _ _ _ _ _ q568 q101 (Int.negSucc 49999) (Int.negSucc 49999) rfl
   have q570 := Oom.fuse_both _ _ _ _ _ _ q569 q155 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
   have q571 := Oom.fuse_cancel _ _ _ _ _ _ q570 q549 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q572 := Oom.fuse_both _ _ _ _ _ _ q571 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q574 := Oom.fuse_left _ _ _ _ _ _ q65 q71 (Int.ofNat 20000) (Int.ofNat 20000) rfl
   have q575 := Oom.fuse_left _ _ _ _ _ _ q574 q101 (Int.negSucc 49999) (Int.negSucc 49999) rfl
   have q576 := Oom.fuse_both _ _ _ _ _ _ q575 q155 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
   have q577 := Oom.fuse_cancel _ _ _ _ _ _ q576 q549 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q578 := Oom.fuse_both _ _ _ _ _ _ q577 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) rfl
   have q580 := Oom.fuse_left _ _ _ _ _ _ q65 q40 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q581 := Oom.fuse_left _ _ _ _ _ _ q580 q71 (Int.ofNat 20000) (Int.ofNat 20000) rfl
   have q582 := Oom.fuse_left _ _ _ _ _ _ q581 q101 (Int.negSucc 49998) (Int.negSucc 49998) rfl
   have q583 := Oom.fuse_both _ _ _ _ _ _ q582 q155 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
   have q584 := Oom.fuse_cancel _ _ _ _ _ _ q583 q549 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q585 := Oom.fuse_both _ _ _ _ _ _ q584 Oom.dotU (Int.ofNat 25) (Int.ofNat 0) (Int.ofNat 25) rfl
   have q587 := Oom.fuse_left _ _ _ _ _ _ q65 q71 (Int.ofNat 20001) (Int.ofNat 20001) rfl
   have q588 := Oom.fuse_left _ _ _ _ _ _ q587 q101 (Int.negSucc 49999) (Int.negSucc 49999) rfl
   have q589 := Oom.fuse_both _ _ _ _ _ _ q588 q155 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
   have q590 := Oom.fuse_cancel _ _ _ _ _ _ q589 q549 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q591 := Oom.fuse_both _ _ _ _ _ _ q590 Oom.dotU (Int.ofNat 24) (Int.ofNat 0) (Int.ofNat 24) rfl
   have q596 := fun (q548 : Oom.Miss false q550 → False) (q551 : Oom.Miss true q436 → Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q555 → Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot
     (Int.negSucc 0) q549 (Oom.dot (Int.negSucc 103) q155 q508))) → Oom.Miss true q556 → Oom.Miss true q441 → Oom.Miss true q442 → False) (q557 : Oom.Miss true q436) (q558 : Oom.Miss true q437) (q559 : Oom.Miss true q439)
     (q560 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 104) q155 q506))) (q561 : Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.negSucc 104) q155 q507))) (q562 : Oom.Miss true (Oom.dot
     (Int.ofNat 25) Oom.dotU (Oom.dot (Int.negSucc 104) q155 q508))) (q563 : Oom.Miss true (Oom.dot (Int.ofNat 24) Oom.dotU (Oom.dot (Int.negSucc 104) q155 q509))) (q564 : Oom.Miss true q441) (q565 : Oom.Miss true q442) => have q594 := (fun
     (q567 : Oom.Holds false q550) => have q573 := (Oom.fuse_pos _ _ _ _ _ _ q572 rfl rfl rfl true _ q560 q567 :); have q579 := (Oom.fuse_pos _ _ _ _ _ _ q578 rfl rfl rfl true _ q561 q567 :);
     have q586 := (Oom.fuse_pos _ _ _ _ _ _ q585 rfl rfl rfl true _ q562 q567 :); have q592 := (Oom.fuse_pos _ _ _ _ _ _ q591 rfl rfl rfl true _ q563 q567 :); (q551 q557 q558 q559 q573 q579 q586 q592 q564 q565 :) :);
     (Oom.pivot _ _ (fun (q566 : Oom.Miss false q550) => q548 q566) q594 :)
   let q598 := Oom.L c.s
   let q599 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q598 (Oom.dot (Int.negSucc 0) q155 Oom.dotZ))
   have q604 := Oom.fuse_right _ _ _ _ _ _ q65 q155 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q605 := Oom.fuse_left _ _ _ _ _ _ q604 q549 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q606 := Oom.fuse_cancel _ _ _ _ _ _ q605 q598 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q607 := Oom.fuse_both _ _ _ _ _ _ q606 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q611 := fun (q597 : Oom.Miss false q599 → False) (q600 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q598 (Oom.dot (Int.ofNat 1) q549 Oom.dotZ))) → False) (q601 : Oom.Miss false q550) => have q609 := (fun
     (q603 : Oom.Holds false q599) => have q608 := (Oom.fuse_pos _ _ _ _ _ _ q607 rfl rfl rfl false _ q601 q603 :); (q600 q608 :) :); (Oom.pivot _ _ (fun (q602 : Oom.Miss false q599) => q597 q602) q609 :)
   let q613 := Oom.L (2 ^ c.S)
   have q615 := fun (q612 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q598 (Oom.dot (Int.negSucc 0) q613 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.s_eq c)))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q613 q598 _ _ rfl) q612)
   have q616 := Oom.fuse_right _ _ _ _ _ _ q59 q155 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q617 := Oom.fuse_left _ _ _ _ _ _ q616 q613 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q618 := Oom.fuse_cancel _ _ _ _ _ _ q617 q598 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q619 := Oom.fuse_both _ _ _ _ _ _ q618 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q620 := Oom.fuse_cancel _ _ _ _ _ _ q65 q155 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q621 := Oom.fuse_cancel _ _ _ _ _ _ q620 q613 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q622 := Oom.fuse_both _ _ _ _ _ _ q621 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q623 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
   have q624 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q613 (Oom.dot (Int.negSucc 0) q155 Oom.dotZ))) q623
   have q625 := Oom.fuse_pos _ _ _ _ _ _ q622 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q624
   have q626 := Oom.fuse_neg _ _ _ _ _ _ q619 rfl rfl rfl false false q625
   let q628 := Oom.L f.d
   let q629 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q628 (Oom.dot (Int.negSucc 0) q598 Oom.dotZ))
   have q634 := Oom.fuse_left _ _ _ _ _ _ q65 q549 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q635 := Oom.fuse_right _ _ _ _ _ _ q634 q598 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q636 := Oom.fuse_cancel _ _ _ _ _ _ q635 q628 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q637 := Oom.fuse_both _ _ _ _ _ _ q636 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q641 := fun (q627 : Oom.Miss false q629 → False) (q630 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q628 (Oom.dot (Int.ofNat 1) q549 Oom.dotZ))) → False) (q631 : Oom.Miss false (Oom.dot
     (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q598 (Oom.dot (Int.ofNat 1) q549 Oom.dotZ)))) => have q639 := (fun (q633 : Oom.Holds false q629) => have q638 := (Oom.fuse_pos _ _ _ _ _ _ q637 rfl rfl rfl false _ q631 q633 :);
     (q630 q638 :) :); (Oom.pivot _ _ (fun (q632 : Oom.Miss false q629) => q627 q632) q639 :)
   have q644 := fun (q642 : Oom.Miss false q629) => Oom.Laws.L_leRow _ _ (@Focus.d_low c f) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q598 q628 _ _ rfl) q642)
   have q645 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.binary c f))
   have q646 := Oom.fuse_right _ _ _ _ _ _ q59 q549 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q647 := Oom.fuse_left _ _ _ _ _ _ q646 (Oom.L q24) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q648 := Oom.fuse_cancel _ _ _ _ _ _ q647 q628 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q649 := Oom.fuse_both _ _ _ _ _ _ q648 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q650 := Oom.fuse_cancel _ _ _ _ _ _ q65 q549 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q651 := Oom.fuse_cancel _ _ _ _ _ _ q650 (Oom.L q24) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q652 := Oom.fuse_both _ _ _ _ _ _ q651 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q653 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q24) (Oom.dot (Int.ofNat 1) q549 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q24))
   have q654 := Oom.fuse_pos _ _ _ _ _ _ q652 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q653
   have q655 := Oom.fuse_neg _ _ _ _ _ _ q649 rfl rfl rfl false false q654
   have q656 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q628 (Oom.dot (Int.ofNat 1) (Oom.L q24) Oom.dotZ)))) _ q645 q655
   have q657 := Oom.combine _ _ _ q611 (Oom.FM.Forward.lift1 _ _ q615 q626) (Oom.combine _ _ _ q641 q644 q656)
   let q659 := Oom.L c.M
   let q660 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q659 q41)
   let q662 := Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot (Int.ofNat 1) q659 (Oom.dot (Int.negSucc 0) q549 (Oom.dot (Int.negSucc 103) q155 (Oom.dot (Int.negSucc 49998) q101 q438))))
   let q663 := Oom.dot (Int.ofNat 33) Oom.dotU (Oom.dot (Int.ofNat 1) q659 (Oom.dot (Int.negSucc 49998) q101 (Oom.dot (Int.ofNat 21002) q71 Oom.dotZ)))
   have q675 := Oom.fuse_right _ _ _ _ _ _ q65 q40 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q676 := Oom.fuse_left _ _ _ _ _ _ q675 q71 (Int.ofNat 20000) (Int.ofNat 20000) rfl
   have q677 := Oom.fuse_left _ _ _ _ _ _ q676 q101 (Int.negSucc 49998) (Int.negSucc 49998) rfl
   have q678 := Oom.fuse_left _ _ _ _ _ _ q677 q155 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q679 := Oom.fuse_left _ _ _ _ _ _ q678 q549 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q680 := Oom.fuse_cancel _ _ _ _ _ _ q679 q659 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q681 := Oom.fuse_both _ _ _ _ _ _ q680 Oom.dotU (Int.ofNat 25) (Int.ofNat 0) (Int.ofNat 25) rfl
   have q683 := Oom.fuse_left _ _ _ _ _ _ q675 q71 (Int.ofNat 21002) (Int.ofNat 21002) rfl
   have q684 := Oom.fuse_left _ _ _ _ _ _ q683 q101 (Int.negSucc 49998) (Int.negSucc 49998) rfl
   have q685 := Oom.fuse_cancel _ _ _ _ _ _ q684 q659 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q686 := Oom.fuse_both _ _ _ _ _ _ q685 Oom.dotU (Int.ofNat 33) (Int.ofNat 0) (Int.ofNat 33) (@Eq.refl ℤ (Int.ofNat 33))
   have q691 := fun (q658 : Oom.Miss false q660 → False)
     (q661 : Oom.Miss true q436 → Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q555 → Oom.Miss true q662 → Oom.Miss true q556 → Oom.Miss true q441 → Oom.Miss true q663 → False) (q664 : Oom.Miss true q436)
     (q665 : Oom.Miss true q437) (q666 : Oom.Miss true q439) (q667 : Oom.Miss true q553) (q668 : Oom.Miss true q555) (q669 : Oom.Miss true (Oom.dot (Int.ofNat 25) Oom.dotU (Oom.dot (Int.negSucc 0) q549 (Oom.dot
     (Int.negSucc 103) q155 q508)))) (q670 : Oom.Miss true q556) (q671 : Oom.Miss true q441) (q672 : Oom.Miss true q442) => have q689 := (fun (q674 : Oom.Holds false q660) =>
     have q682 := (Oom.fuse_pos _ _ _ _ _ _ q681 rfl rfl rfl true _ q669 q674 :); have q687 := (Oom.fuse_pos _ _ _ _ _ _ q686 rfl rfl rfl true _ q672 q674 :); (q661 q664 q665 q666 q667 q668 q682 q670 q671 q687 :) :);
     (Oom.pivot _ _ (fun (q673 : Oom.Miss false q660) => q658 q673) q689 :)
   have q692 := Oom.fuse_right _ _ _ _ _ _ q59 q40 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q693 := Oom.fuse_left _ _ _ _ _ _ q692 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q694 := Oom.fuse_cancel _ _ _ _ _ _ q693 q659 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q695 := Oom.fuse_both _ _ _ _ _ _ q694 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q696 := Oom.fuse_cancel _ _ _ _ _ _ q65 q40 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q697 := Oom.fuse_cancel _ _ _ _ _ _ q696 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q698 := Oom.fuse_both _ _ _ _ _ _ q697 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q699 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M :))
   have q700 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.M)) q41) :) q699
   have q701 := Oom.fuse_pos _ _ _ _ _ _ q698 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q700
   have q702 := Oom.fuse_neg _ _ _ _ _ _ q695 rfl rfl rfl false false q701
   have q703 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q659 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.M)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ (Scale.M_upper c)) q702
   let q705 := Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) q659 Oom.dotZ)
   let q707 := Oom.dot (Int.negSucc 0) q659 Oom.dotZ
   let q708 := Oom.dot (Int.negSucc 6) Oom.dotU q707
   have q720 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 66)
   have q721 := Oom.fuse_cancel _ _ _ _ _ _ q720 q659 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q722 := Oom.fuse_both _ _ _ _ _ _ q721 Oom.dotU (Int.negSucc 6) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q724 := Oom.fuse_left _ _ _ _ _ _ q65 q71 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q725 := Oom.fuse_left _ _ _ _ _ _ q724 q101 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q726 := Oom.fuse_cancel _ _ _ _ _ _ q725 q659 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q727 := Oom.fuse_both _ _ _ _ _ _ q726 Oom.dotU (Int.negSucc 4) (Int.negSucc 58) (Int.negSucc 63) rfl
   have q732 := fun (q704 : Oom.Miss false q705 → False) (q706 : Oom.Miss true q708 → Oom.Miss true (Oom.dot (Int.negSucc 4) Oom.dotU (Oom.dot
     (Int.negSucc 0) q659 q435)) → Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q555 → Oom.Miss true q662 → Oom.Miss true q556 → Oom.Miss true q441 → Oom.Miss true q663 → False) (q709 : Oom.Miss true q436)
     (q710 : Oom.Miss true q437) (q711 : Oom.Miss true q439) (q712 : Oom.Miss true q553) (q713 : Oom.Miss true q555) (q714 : Oom.Miss true q662) (q715 : Oom.Miss true q556) (q716 : Oom.Miss true q441) (q717 : Oom.Miss true q663) =>
     have q730 := (fun (q719 : Oom.Holds false q705) => have q723 := (Oom.fuse_pos _ _ _ _ _ _ q722 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q719 :);
     have q728 := (Oom.fuse_pos _ _ _ _ _ _ q727 rfl rfl rfl true _ q709 q719 :); (q706 q723 q728 q710 q711 q712 q713 q714 q715 q716 q717 :) :); (Oom.pivot _ _ (fun (q718 : Oom.Miss false q705) => q704 q718) q730 :)
   have q735 := fun (q733 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q659 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.M_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q659 _ _ rfl) q733)
   have q736 := Oom.fuse_left _ _ _ _ _ _ q59 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q737 := Oom.fuse_cancel _ _ _ _ _ _ q736 q659 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q738 := Oom.fuse_both _ _ _ _ _ _ q737 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
   have q739 := Oom.fuse_cancel _ _ _ _ _ _ q65 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q740 := Oom.fuse_both _ _ _ _ _ _ q739 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
   have q741 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
   have q742 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) q741
   have q743 := Oom.fuse_pos _ _ _ _ _ _ q740 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q742
   have q744 := Oom.fuse_neg _ _ _ _ _ _ q738 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q743
   let q746 := Oom.L c.R0
   let q747 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q746 (Oom.dot (Int.ofNat 1) q71 Oom.dotZ))
   let q749 := Oom.dot (Int.negSucc 0) q659 (Oom.dot (Int.negSucc 0) q101 Oom.dotZ)
   let q750 := Oom.dot (Int.negSucc 4) Oom.dotU (Oom.dot (Int.ofNat 1) q746 q749)
   have q763 := Oom.fuse_right _ _ _ _ _ _ q65 q71 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q764 := Oom.fuse_left _ _ _ _ _ _ q763 q101 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q765 := Oom.fuse_left _ _ _ _ _ _ q764 q659 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q766 := Oom.fuse_cancel _ _ _ _ _ _ q765 q746 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q767 := Oom.fuse_both _ _ _ _ _ _ q766 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) rfl
   have q769 := Oom.fuse_both _ _ _ _ _ _ q65 q71 (Int.ofNat 20000) (Int.ofNat 1) (Int.ofNat 20001) rfl
   have q770 := Oom.fuse_left _ _ _ _ _ _ q769 q101 (Int.negSucc 49999) (Int.negSucc 49999) rfl
   have q771 := Oom.fuse_left _ _ _ _ _ _ q770 q155 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q772 := Oom.fuse_left _ _ _ _ _ _ q771 q549 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q773 := Oom.fuse_cancel _ _ _ _ _ _ q772 q746 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q774 := Oom.fuse_both _ _ _ _ _ _ q773 Oom.dotU (Int.ofNat 24) (Int.ofNat 0) (Int.ofNat 24) rfl
   have q779 := fun (q745 : Oom.Miss false q747 → False) (q748 : Oom.Miss true q708 → Oom.Miss true q750 → Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q555 → Oom.Miss true q662 → Oom.Miss true (Oom.dot
     (Int.ofNat 24) Oom.dotU (Oom.dot (Int.ofNat 1) q746 q554)) → Oom.Miss true q441 → Oom.Miss true q663 → False) (q751 : Oom.Miss true q708) (q752 : Oom.Miss true (Oom.dot (Int.negSucc 4) Oom.dotU (Oom.dot (Int.negSucc 0) q659 q435)))
     (q753 : Oom.Miss true q437) (q754 : Oom.Miss true q439) (q755 : Oom.Miss true q553) (q756 : Oom.Miss true q555) (q757 : Oom.Miss true q662) (q758 : Oom.Miss true q556) (q759 : Oom.Miss true q441) (q760 : Oom.Miss true q663) =>
     have q777 := (fun (q762 : Oom.Holds false q747) => have q768 := (Oom.fuse_pos _ _ _ _ _ _ q767 rfl rfl rfl true _ q752 q762 :); have q775 := (Oom.fuse_pos _ _ _ _ _ _ q774 rfl rfl rfl true _ q758 q762 :);
     (q748 q751 q768 q753 q754 q755 q756 q757 q775 q759 q760 :) :); (Oom.pivot _ _ (fun (q761 : Oom.Miss false q747) => q745 q761) q777 :)
   have q780 := Oom.fuse_right _ _ _ _ _ _ q59 q71 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q781 := Oom.fuse_left _ _ _ _ _ _ q780 (Oom.L (2 ^ c.R0) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q782 := Oom.fuse_cancel _ _ _ _ _ _ q781 q746 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q783 := Oom.fuse_both _ _ _ _ _ _ q782 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q784 := Oom.fuse_cancel _ _ _ _ _ _ q65 q71 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q785 := Oom.fuse_cancel _ _ _ _ _ _ q784 (Oom.L (2 ^ c.R0) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q786 := Oom.fuse_both _ _ _ _ _ _ q785 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q787 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R0 :))
   have q788 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R0)) (Oom.dot (Int.ofNat 1) q71 Oom.dotZ)) :) q787
   have q789 := Oom.fuse_pos _ _ _ _ _ _ q786 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q788
   have q790 := Oom.fuse_neg _ _ _ _ _ _ q783 rfl rfl rfl false false q789
   let q791 := Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R0)) Oom.dotZ
   have q792 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q746 q791))) _ (Oom.Laws.L_leRow _ _ (Scale.R0_upper c)) q790
   let q794 := Nat.card (Fin q3 × Fin f.b)
   let q795 := Oom.L q794
   let q796 := Oom.dot (Int.ofNat 20000) q71 q25
   let q797 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q795 q796)
   let q799 := Oom.dot (Int.ofNat 1) q795 q552
   let q800 := Oom.dot (Int.ofNat 8) Oom.dotU q799
   let q801 := Oom.dot (Int.ofNat 1) q795 (Oom.dot (Int.ofNat 1) q659 (Oom.dot (Int.negSucc 0) q549 (Oom.dot (Int.negSucc 103) q155 (Oom.dot (Int.negSucc 49998) q101 q28))))
   let q802 := Oom.dot (Int.ofNat 25) Oom.dotU q801
   let q803 := Oom.dot (Int.ofNat 1) q795 (Oom.dot (Int.ofNat 1) q746 q552)
   let q804 := Oom.dot (Int.ofNat 24) Oom.dotU q803
   let q805 := Oom.dot (Int.ofNat 1002) q71 q28
   have q818 := Oom.fuse_cancel _ _ _ _ _ _ q65 (Oom.V q24) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q819 := Oom.fuse_right _ _ _ _ _ _ q818 q71 (Int.ofNat 20000) (Int.ofNat 20000) rfl
   have q820 := Oom.fuse_left _ _ _ _ _ _ q819 q101 (Int.negSucc 49999) (Int.negSucc 49999) rfl
   have q821 := Oom.fuse_left _ _ _ _ _ _ q820 q155 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q822 := Oom.fuse_left _ _ _ _ _ _ q821 q549 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q823 := Oom.fuse_cancel _ _ _ _ _ _ q822 q795 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q824 := Oom.fuse_both _ _ _ _ _ _ q823 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) rfl
   have q826 := Oom.fuse_left _ _ _ _ _ _ q819 q101 (Int.negSucc 49998) (Int.negSucc 49998) rfl
   have q827 := Oom.fuse_left _ _ _ _ _ _ q826 q155 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q828 := Oom.fuse_left _ _ _ _ _ _ q827 q549 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q829 := Oom.fuse_left _ _ _ _ _ _ q828 q659 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q830 := Oom.fuse_cancel _ _ _ _ _ _ q829 q795 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q831 := Oom.fuse_both _ _ _ _ _ _ q830 Oom.dotU (Int.ofNat 25) (Int.ofNat 0) (Int.ofNat 25) rfl
   have q833 := Oom.fuse_left _ _ _ _ _ _ q822 q746 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q834 := Oom.fuse_cancel _ _ _ _ _ _ q833 q795 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q835 := Oom.fuse_both _ _ _ _ _ _ q834 Oom.dotU (Int.ofNat 24) (Int.ofNat 0) (Int.ofNat 24) (@Eq.refl ℤ (Int.ofNat 24))
   have q837 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
   have q838 := Oom.fuse_cancel _ _ _ _ _ _ q837 (Oom.V q24) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q839 := Oom.fuse_both _ _ _ _ _ _ q838 q71 (Int.ofNat 1002) (Int.ofNat 20000) (Int.ofNat 10501) rfl
   have q840 := Oom.fuse_left _ _ _ _ _ _ q839 q101 (Int.negSucc 49999) (Int.negSucc 24999) rfl
   have q841 := Oom.fuse_cancel _ _ _ _ _ _ q840 q795 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q842 := Oom.fuse_both _ _ _ _ _ _ q841 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 8) rfl
   have q844 := Oom.fuse_both _ _ _ _ _ _ q818 q71 (Int.ofNat 1002) (Int.ofNat 20000) (Int.ofNat 21002) rfl
   have q845 := Oom.fuse_left _ _ _ _ _ _ q844 q101 (Int.negSucc 49998) (Int.negSucc 49998) rfl
   have q846 := Oom.fuse_left _ _ _ _ _ _ q845 q659 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q847 := Oom.fuse_cancel _ _ _ _ _ _ q846 q795 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q848 := Oom.fuse_both _ _ _ _ _ _ q847 Oom.dotU (Int.ofNat 33) (Int.ofNat 0) (Int.ofNat 33) rfl
   have q853 := fun (q793 : Oom.Miss false q797 → False)
     (q798 : Oom.Miss true q708 → Oom.Miss true q750 → Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q800 → Oom.Miss true q802 → Oom.Miss true q804 → Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot
     (Int.ofNat 1) q795 (Oom.dot (Int.negSucc 49999) q101 q805))) → Oom.Miss true (Oom.dot (Int.ofNat 33) Oom.dotU (Oom.dot (Int.ofNat 1) q795 (Oom.dot (Int.ofNat 1) q659 (Oom.dot (Int.negSucc 49998) q101 q805)))) → False)
     (q806 : Oom.Miss true q708) (q807 : Oom.Miss true q750) (q808 : Oom.Miss true q437) (q809 : Oom.Miss true q439) (q810 : Oom.Miss true q553) (q811 : Oom.Miss true q555) (q812 : Oom.Miss true q662) (q813 : Oom.Miss true (Oom.dot
     (Int.ofNat 24) Oom.dotU (Oom.dot (Int.ofNat 1) q746 q554))) (q814 : Oom.Miss true q441) (q815 : Oom.Miss true q663) => have q851 := (fun (q817 : Oom.Holds false q797) =>
     have q825 := (Oom.fuse_pos _ _ _ _ _ _ q824 rfl rfl rfl true _ q811 q817 :); have q832 := (Oom.fuse_pos _ _ _ _ _ _ q831 rfl rfl rfl true _ q812 q817 :); have q836 := (Oom.fuse_pos _ _ _ _ _ _ q835 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q813 q817 :); have q843 := (Oom.fuse_pos _ _ _ _ _ _ q842 rfl rfl rfl true _ q814 q817 :); have q849 := (Oom.fuse_pos _ _ _ _ _ _ q848 rfl rfl rfl true _ q815 q817 :);
     (q798 q806 q807 q808 q809 q810 q825 q832 q836 q843 q849 :) :); (Oom.pivot _ _ (fun (q816 : Oom.Miss false q797) => q793 q816) q851 :)
   have q854 := Oom.fuse_right _ _ _ _ _ _ q59 (Oom.V q24) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q855 := Oom.fuse_right _ _ _ _ _ _ q854 q71 (Int.ofNat 20000) (Int.negSucc 19999) rfl
   let q856 := Oom.L (Nat.card (Fin q3) * Nat.card (Fin f.b))
   have q857 := Oom.fuse_left _ _ _ _ _ _ q855 q856 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q858 := Oom.fuse_cancel _ _ _ _ _ _ q857 q795 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q859 := Oom.fuse_both _ _ _ _ _ _ q858 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q861 := Oom.L (Nat.card (Fin f.b))
   have q864 := fun (q860 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q856 (Oom.dot (Int.ofNat 1) q861 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Fin q3))) Oom.dotZ))))) (q862 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q856 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q856 _ _ _ (@Oom.Order.step _ _ _ q861 _ _ rfl) rfl) q860) q862
   have q865 := Oom.fuse_left _ _ _ _ _ _ q855 (Oom.L (Nat.card (Fin q3))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q866 := Oom.fuse_left _ _ _ _ _ _ q865 q861 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q867 := Oom.fuse_cancel _ _ _ _ _ _ q866 q856 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q868 := Oom.fuse_both _ _ _ _ _ _ q867 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q869 := Oom.fuse_left _ _ _ _ _ _ q818 q71 (Int.negSucc 19999) (Int.negSucc 19999) rfl
   have q870 := Oom.fuse_left _ _ _ _ _ _ q869 (Oom.L (Nat.card (Fin q3))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q871 := Oom.fuse_cancel _ _ _ _ _ _ q870 q861 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q872 := Oom.fuse_both _ _ _ _ _ _ q871 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q873 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q3))
   have q874 := Oom.fuse_right _ _ _ _ _ _ q59 q71 (Int.ofNat 20000) (Int.negSucc 19999) rfl
   have q875 := Oom.fuse_left _ _ _ _ _ _ q874 (Oom.L q3) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q876 := Oom.fuse_cancel _ _ _ _ _ _ q875 (Oom.L (Nat.card (Fin q3))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q877 := Oom.fuse_both _ _ _ _ _ _ q876 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q878 := Oom.eq_le q3 _ (@Eq.refl ℕ (c.r0 ^ shield 20000 :))
   have q879 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r0 ^ shield 20000 :)) _ (shield_eq 20000) (@Eq.refl Bool true)
   have q880 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20000)
   have q881 := Oom.fuse_right _ _ _ _ _ _ q880 q71 (Int.ofNat 20000) (Int.negSucc 0) rfl
   let q882 := Oom.L c.r0
   have q883 := Oom.fuse_left _ _ _ _ _ _ q881 q882 (Int.ofNat 20000) (Int.ofNat 1) rfl
   let q884 := Oom.L (c.r0 ^ shield 20000)
   have q885 := Oom.fuse_cancel _ _ _ _ _ _ q883 q884 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q886 := Oom.fuse_both _ _ _ _ _ _ q885 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q887 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
   have q888 := Oom.fuse_cancel _ _ _ _ _ _ q781 q882 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q889 := Oom.fuse_both _ _ _ _ _ _ q888 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q890 := Oom.fuse_neg _ _ _ _ _ _ q889 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q789
   have q891 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q882 q791))) _ q887 q890
   have q892 := Oom.fuse_cancel _ _ _ _ _ _ q784 q882 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q893 := Oom.fuse_both _ _ _ _ _ _ q892 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q894 := Oom.fuse_pos _ _ _ _ _ _ q893 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q891)
   have q895 := Oom.fuse_neg _ _ _ _ _ _ q886 rfl rfl rfl false false q894
   have q896 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000) (Int.ofNat 1)
   have q897 := Oom.fuse_right _ _ _ _ _ _ q896 q40 (Int.negSucc 999999999999999999) (Int.negSucc 19999999999999999999999) rfl
   have q898 := Oom.fuse_cancel _ _ _ _ _ _ q897 q71 (Int.negSucc 19999) (Int.ofNat 1) rfl
   have q899 := Oom.fuse_both _ _ _ _ _ _ q898 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q900 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q58 q69)
   have q901 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000000000000000000000) (Int.ofNat 20000000000000000000000000000000000000001)
   have q902 := Oom.fuse_cancel _ _ _ _ _ _ q901 q40 (Int.negSucc 19999999999999999999999) (Int.ofNat 1) rfl
   have q903 := Oom.fuse_both _ _ _ _ _ _ q902 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q904 := Oom.fuse_pos _ _ _ _ _ _ q903 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q900
   have q905 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q89 q99)
   have q906 := Oom.fuse_pos _ _ _ _ _ _ q899 rfl rfl rfl true _ q904 q905
   have q907 := Oom.fuse_cancel _ _ _ _ _ _ q874 q884 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q908 := Oom.fuse_both _ _ _ _ _ _ q907 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q909 := Oom.fuse_neg _ _ _ _ _ _ q908 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q906
   have q910 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q884 (Oom.dot (Int.ofNat 20000) q882 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q884 Oom.dotZ))) _ q879 q895 q909
   have q911 := Oom.fuse_cancel _ _ _ _ _ _ q65 q71 (Int.negSucc 19999) (Int.ofNat 20000) rfl
   have q912 := Oom.fuse_cancel _ _ _ _ _ _ q911 q884 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q913 := Oom.fuse_both _ _ _ _ _ _ q912 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q914 := Oom.fuse_pos _ _ _ _ _ _ q913 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q910)
   have q915 := Oom.fuse_left _ _ _ _ _ _ q874 q884 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q916 := Oom.fuse_cancel _ _ _ _ _ _ q915 (Oom.L q3) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q917 := Oom.fuse_both _ _ _ _ _ _ q916 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q918 := Oom.fuse_neg _ _ _ _ _ _ q917 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q914
   have q919 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3) (Oom.dot (Int.ofNat 1) q884 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q878) q918
   have q920 := Oom.fuse_cancel _ _ _ _ _ _ q911 (Oom.L q3) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q921 := Oom.fuse_both _ _ _ _ _ _ q920 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q922 := Oom.fuse_pos _ _ _ _ _ _ q921 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q919)
   have q923 := Oom.fuse_neg _ _ _ _ _ _ q877 rfl rfl rfl false false q922
   have q924 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin q3))) (Oom.dot (Int.ofNat 1) (Oom.L q3) Oom.dotZ)))) _ q873 q923
   have q925 := Oom.fuse_cancel _ _ _ _ _ _ q911 (Oom.L (Nat.card (Fin q3))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q926 := Oom.fuse_both _ _ _ _ _ _ q925 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q927 := Oom.fuse_pos _ _ _ _ _ _ q926 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q924)
   have q928 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin f.b))
   have q929 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.b_eq c f))
   have q930 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ f.d :))
   have q931 := Oom.fuse_left _ _ _ _ _ _ q854 (Oom.V f.d) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q932 := Oom.L (2 ^ f.d)
   have q933 := Oom.fuse_cancel _ _ _ _ _ _ q931 q932 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q934 := Oom.fuse_both _ _ _ _ _ _ q933 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q935 := Oom.fuse_cancel _ _ _ _ _ _ q818 (Oom.V f.d) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q936 := Oom.fuse_both _ _ _ _ _ _ q935 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q937 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V f.d) q25)) q304
   have q938 := Oom.fuse_pos _ _ _ _ _ _ q936 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q937
   have q939 := Oom.fuse_neg _ _ _ _ _ _ q934 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q938
   have q940 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q932 (Oom.dot (Int.ofNat 1) (Oom.V f.d) Oom.dotZ)))) _ q930 q939
   have q941 := Oom.fuse_cancel _ _ _ _ _ _ q818 q932 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q942 := Oom.fuse_both _ _ _ _ _ _ q941 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q943 := Oom.fuse_pos _ _ _ _ _ _ q942 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q940)
   have q944 := Oom.fuse_left _ _ _ _ _ _ q854 q932 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q945 := Oom.L f.b
   have q946 := Oom.fuse_cancel _ _ _ _ _ _ q944 q945 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q947 := Oom.fuse_both _ _ _ _ _ _ q946 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q948 := Oom.fuse_neg _ _ _ _ _ _ q947 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q943
   have q949 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q945 (Oom.dot (Int.ofNat 1) q932 Oom.dotZ)))) _ q929 q948
   have q950 := Oom.fuse_cancel _ _ _ _ _ _ q818 q945 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q951 := Oom.fuse_both _ _ _ _ _ _ q950 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q952 := Oom.fuse_pos _ _ _ _ _ _ q951 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q949)
   have q953 := Oom.fuse_left _ _ _ _ _ _ q854 q945 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q954 := Oom.fuse_cancel _ _ _ _ _ _ q953 q861 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q955 := Oom.fuse_both _ _ _ _ _ _ q954 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q956 := Oom.fuse_neg _ _ _ _ _ _ q955 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q952
   have q957 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q861 (Oom.dot (Int.ofNat 1) q945 Oom.dotZ)))) _ q928 q956
   have q958 := Oom.fuse_pos _ _ _ _ _ _ q872 rfl rfl rfl true _ q927 (Oom.FM.Forward.toHolds _ _ q957)
   have q959 := Oom.fuse_neg _ _ _ _ _ _ q868 rfl rfl rfl false false q958
   have q960 := Oom.fuse_left _ _ _ _ _ _ q896 (Oom.V q24) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q961 := Oom.fuse_right _ _ _ _ _ _ q960 q40 (Int.negSucc 999999999999999999) (Int.negSucc 19999999999999999999999) rfl
   have q962 := Oom.fuse_cancel _ _ _ _ _ _ q961 q71 (Int.negSucc 19999) (Int.ofNat 1) rfl
   have q963 := Oom.fuse_both _ _ _ _ _ _ q962 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q964 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000000000000000000000) (Int.ofNat 1)
   have q965 := Oom.fuse_left _ _ _ _ _ _ q964 (Oom.V q24) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q966 := Oom.fuse_cancel _ _ _ _ _ _ q965 q40 (Int.negSucc 19999999999999999999999) (Int.ofNat 1) rfl
   have q967 := Oom.fuse_both _ _ _ _ _ _ q966 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 20000000000000000000000000000000000000000) rfl
   have q968 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20000000000000000000000000000000000000001)
   have q969 := Oom.fuse_cancel _ _ _ _ _ _ q968 (Oom.V q24) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q970 := Oom.fuse_both _ _ _ _ _ _ q969 Oom.dotU (Int.negSucc 20000000000000000000000000000000000000000) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q971 := Oom.fuse_pos _ _ _ _ _ _ q970 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor q24))
   have q972 := Oom.fuse_pos _ _ _ _ _ _ q967 rfl rfl rfl true _ q971 q900
   have q973 := Oom.fuse_pos _ _ _ _ _ _ q963 rfl rfl rfl true _ q972 q905
   have q974 := Oom.fuse_cancel _ _ _ _ _ _ q855 q856 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q975 := Oom.fuse_both _ _ _ _ _ _ q974 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q976 := Oom.fuse_neg _ _ _ _ _ _ q975 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q973
   have q977 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q864 q959 q976)
   have q978 := Oom.fuse_cancel _ _ _ _ _ _ q818 q71 (Int.negSucc 19999) (Int.ofNat 20000) rfl
   have q979 := Oom.fuse_cancel _ _ _ _ _ _ q978 q856 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q980 := Oom.fuse_both _ _ _ _ _ _ q979 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q981 := Oom.fuse_pos _ _ _ _ _ _ q980 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q977
   have q982 := Oom.fuse_neg _ _ _ _ _ _ q859 rfl rfl rfl false false q981
   have q983 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q795 (Oom.dot (Int.ofNat 1) q856 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q794 _ (@Oom.eq_le q794 _ (@Nat.card_prod _ _))) q982
   let q985 := Oom.L q7
   let q986 := Oom.dot (Int.ofNat 12) Oom.dotU (Oom.dot (Int.negSucc 0) q985 (Oom.dot (Int.ofNat 1) q549 (Oom.dot (Int.ofNat 104) q155 (Oom.dot (Int.ofNat 1002) q71 Oom.dotZ))))
   let q988 := Oom.dot (Int.ofNat 1) q985 q799
   let q989 := Oom.dot (Int.ofNat 21) Oom.dotU (Oom.dot (Int.ofNat 1) q985 q801)
   have q1002 := Oom.fuse_right _ _ _ _ _ _ q568 q71 (Int.ofNat 1002) (Int.ofNat 1002) rfl
   have q1003 := Oom.fuse_left _ _ _ _ _ _ q1002 q101 (Int.negSucc 49999) (Int.negSucc 49999) rfl
   have q1004 := Oom.fuse_cancel _ _ _ _ _ _ q1003 q155 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1005 := Oom.fuse_cancel _ _ _ _ _ _ q1004 q549 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1006 := Oom.fuse_left _ _ _ _ _ _ q1005 q795 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1007 := Oom.fuse_cancel _ _ _ _ _ _ q1006 q985 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1008 := Oom.fuse_both _ _ _ _ _ _ q1007 Oom.dotU (Int.ofNat 4) (Int.ofNat 12) (Int.ofNat 16) rfl
   have q1010 := Oom.fuse_left _ _ _ _ _ _ q1002 q101 (Int.negSucc 49998) (Int.negSucc 49998) rfl
   have q1011 := Oom.fuse_cancel _ _ _ _ _ _ q1010 q155 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1012 := Oom.fuse_cancel _ _ _ _ _ _ q1011 q549 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1013 := Oom.fuse_left _ _ _ _ _ _ q1012 q659 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1014 := Oom.fuse_left _ _ _ _ _ _ q1013 q795 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1015 := Oom.fuse_cancel _ _ _ _ _ _ q1014 q985 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1016 := Oom.fuse_both _ _ _ _ _ _ q1015 Oom.dotU (Int.ofNat 21) (Int.ofNat 12) (Int.ofNat 33) rfl
   have q1021 := fun (q984 : Oom.Miss false q986 → False)
     (q987 : Oom.Miss true q708 → Oom.Miss true q750 → Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q800 → Oom.Miss true q802 → Oom.Miss true q804 → Oom.Miss true (Oom.dot
     (Int.ofNat 4) Oom.dotU q988) → Oom.Miss true q989 → False) (q990 : Oom.Miss true q708) (q991 : Oom.Miss true q750) (q992 : Oom.Miss true q437) (q993 : Oom.Miss true q439) (q994 : Oom.Miss true q553) (q995 : Oom.Miss true q800)
     (q996 : Oom.Miss true q802) (q997 : Oom.Miss true q804) (q998 : Oom.Miss true (Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.ofNat 1) q795 (Oom.dot (Int.negSucc 49999) q101 q805)))) (q999 : Oom.Miss true (Oom.dot
     (Int.ofNat 33) Oom.dotU (Oom.dot (Int.ofNat 1) q795 (Oom.dot (Int.ofNat 1) q659 (Oom.dot (Int.negSucc 49998) q101 q805))))) => have q1019 := (fun (q1001 : Oom.Holds false q986) =>
     have q1009 := (Oom.fuse_pos _ _ _ _ _ _ q1008 rfl rfl rfl true _ q998 q1001 :); have q1017 := (Oom.fuse_pos _ _ _ _ _ _ q1016 rfl rfl rfl true _ q999 q1001 :); (q987 q990 q991 q992 q993 q994 q995 q996 q997 q1009 q1017 :) :);
     (Oom.pivot _ _ (fun (q1000 : Oom.Miss false q986) => q984 q1000) q1019 :)
   let q1023 := Oom.L q6
   have q1026 := fun (q1022 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q985 (Oom.dot (Int.ofNat 1) q1023 (Oom.dot (Int.ofNat 1) (Oom.L 4096) Oom.dotZ))))) (q1024 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q985 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q7)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q985 _ _ _
     (@Oom.Order.step _ _ _ q1023 _ _ rfl) rfl) q1022) q1024
   have q1027 := Oom.fuse_right _ _ _ _ _ _ q59 q71 (Int.ofNat 1002) (Int.negSucc 1001) rfl
   have q1028 := Oom.fuse_right _ _ _ _ _ _ q1027 q155 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q1029 := Oom.fuse_right _ _ _ _ _ _ q1028 q549 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1030 := Oom.fuse_left _ _ _ _ _ _ q1029 (Oom.L 4096) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1031 := Oom.fuse_left _ _ _ _ _ _ q1030 q1023 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1032 := Oom.fuse_cancel _ _ _ _ _ _ q1031 q985 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1033 := Oom.fuse_both _ _ _ _ _ _ q1032 Oom.dotU (Int.ofNat 0) (Int.ofNat 12) (Int.negSucc 11) rfl
   have q1034 := Oom.fuse_cancel _ _ _ _ _ _ q65 q71 (Int.negSucc 1001) (Int.ofNat 1002) rfl
   have q1035 := Oom.fuse_cancel _ _ _ _ _ _ q1034 q155 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1036 := Oom.fuse_cancel _ _ _ _ _ _ q1035 q549 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1037 := Oom.fuse_left _ _ _ _ _ _ q1036 (Oom.L 4096) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1038 := Oom.fuse_cancel _ _ _ _ _ _ q1037 q1023 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1039 := Oom.fuse_both _ _ _ _ _ _ q1038 Oom.dotU (Int.negSucc 11) (Int.ofNat 0) (Int.negSucc 11) rfl
   let q1041 := Nat.card (Fin q5 × g.F.Site)
   let q1042 := Nat.card (Fin (spool f))
   let q1043 := q1041 * q1042
   let q1044 := Oom.L q1043
   let q1045 := Oom.L q1042
   let q1046 := Oom.L q1041
   have q1049 := fun (q1040 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1044 (Oom.dot (Int.ofNat 1) q1045 (Oom.dot (Int.ofNat 1) q1046 Oom.dotZ))))) (q1047 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1044 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1043)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1044 _ _ _ (@Oom.Order.step _ _ q1046 q1045 _ _ rfl) rfl) q1040) q1047
   have q1050 := Oom.fuse_left _ _ _ _ _ _ q1029 q1046 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1051 := Oom.fuse_left _ _ _ _ _ _ q1050 q1045 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1052 := Oom.fuse_cancel _ _ _ _ _ _ q1051 q1044 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1053 := Oom.fuse_both _ _ _ _ _ _ q1052 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1054 := Oom.fuse_both _ _ _ _ _ _ q65 q71 (Int.negSucc 1001) (Int.ofNat 1000) (Int.negSucc 1) rfl
   have q1055 := Oom.fuse_cancel _ _ _ _ _ _ q1054 q155 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1056 := Oom.fuse_cancel _ _ _ _ _ _ q1055 q549 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1057 := Oom.fuse_left _ _ _ _ _ _ q1056 q1046 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1058 := Oom.fuse_cancel _ _ _ _ _ _ q1057 q1045 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1059 := Oom.fuse_both _ _ _ _ _ _ q1058 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1060 := Oom.fuse_right _ _ _ _ _ _ q59 q71 (Int.ofNat 2) (Int.negSucc 1) rfl
   let q1061 := Nat.card (Fin q5)
   let q1062 := Nat.card g.F.Site
   let q1063 := q1061 * q1062
   let q1064 := Oom.L q1063
   have q1065 := Oom.fuse_left _ _ _ _ _ _ q1060 q1064 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1066 := Oom.fuse_cancel _ _ _ _ _ _ q1065 q1046 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1067 := Oom.fuse_both _ _ _ _ _ _ q1066 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1071 := fun (q1068 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1064 (Oom.dot (Int.ofNat 1) (Oom.L q1062) (Oom.dot (Int.ofNat 1) (Oom.L q1061) Oom.dotZ))))) (q1069 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1064 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1063)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1064 _ _ _
     (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1068) q1069
   have q1072 := Oom.fuse_left _ _ _ _ _ _ q1060 (Oom.L q1061) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1073 := Oom.fuse_left _ _ _ _ _ _ q1072 (Oom.L q1062) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1074 := Oom.fuse_cancel _ _ _ _ _ _ q1073 q1064 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1075 := Oom.fuse_both _ _ _ _ _ _ q1074 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1076 := Oom.fuse_both _ _ _ _ _ _ q65 q71 (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1077 := Oom.fuse_left _ _ _ _ _ _ q1076 (Oom.L q1061) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1078 := Oom.fuse_cancel _ _ _ _ _ _ q1077 (Oom.L q1062) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1079 := Oom.fuse_both _ _ _ _ _ _ q1078 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1080 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q5))
   have q1081 := Oom.Laws.L_leRow _ _ (@Base.P_m c.k c.M g.toBase)
   have q1082 := Oom.fuse_left _ _ _ _ _ _ q780 q882 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1083 := g.P
   have q1084 := Oom.fuse_cancel _ _ _ _ _ _ q1082 (Oom.L q1083) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1085 := Oom.fuse_both _ _ _ _ _ _ q1084 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1086 := Oom.fuse_neg _ _ _ _ _ _ q1085 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q894
   have q1087 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1083) (Oom.dot (Int.ofNat 1) q882 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@P_upper c g)) q1086
   have q1088 := Oom.fuse_cancel _ _ _ _ _ _ q784 (Oom.L q1083) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1089 := Oom.fuse_both _ _ _ _ _ _ q1088 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1090 := Oom.fuse_pos _ _ _ _ _ _ q1089 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1087)
   have q1091 := Oom.fuse_left _ _ _ _ _ _ q780 (Oom.L q1083) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1092 := Oom.fuse_cancel _ _ _ _ _ _ q1091 (Oom.L q5) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1093 := Oom.fuse_both _ _ _ _ _ _ q1092 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1094 := Oom.fuse_neg _ _ _ _ _ _ q1093 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1090
   have q1095 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q5) (Oom.dot (Int.ofNat 1) (Oom.L q1083) Oom.dotZ)))) _ q1081 q1094
   have q1096 := Oom.fuse_cancel _ _ _ _ _ _ q784 (Oom.L q5) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1097 := Oom.fuse_both _ _ _ _ _ _ q1096 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1098 := Oom.fuse_pos _ _ _ _ _ _ q1097 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1095)
   have q1099 := Oom.fuse_left _ _ _ _ _ _ q780 (Oom.L q5) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1100 := Oom.fuse_cancel _ _ _ _ _ _ q1099 (Oom.L q1061) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1101 := Oom.fuse_both _ _ _ _ _ _ q1100 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1102 := Oom.fuse_neg _ _ _ _ _ _ q1101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1098
   have q1103 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1061) (Oom.dot (Int.ofNat 1) (Oom.L q5) Oom.dotZ)))) _ q1080 q1102
   have q1104 := Oom.fuse_cancel _ _ _ _ _ _ q784 (Oom.L q1061) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1105 := Oom.fuse_both _ _ _ _ _ _ q1104 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1106 := Oom.fuse_pos _ _ _ _ _ _ q1105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1103)
   have q1107 := Oom.Laws.L_leRow _ _ (@Base.P_site c.k c.M g.toBase)
   have q1108 := Oom.fuse_cancel _ _ _ _ _ _ q1091 (Oom.L q1062) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1109 := Oom.fuse_both _ _ _ _ _ _ q1108 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1110 := Oom.fuse_neg _ _ _ _ _ _ q1109 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1090
   have q1111 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1062) (Oom.dot (Int.ofNat 1) (Oom.L q1083) Oom.dotZ)))) _ q1107 q1110
   have q1112 := Oom.fuse_pos _ _ _ _ _ _ q1079 rfl rfl rfl true _ q1106 (Oom.FM.Forward.toHolds _ _ q1111)
   have q1113 := Oom.fuse_neg _ _ _ _ _ _ q1075 rfl rfl rfl false false q1112
   have q1114 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
   have q1115 := Oom.fuse_right _ _ _ _ _ _ q1114 q40 (Int.negSucc 999999999999999999) (Int.negSucc 1999999999999999999) rfl
   have q1116 := Oom.fuse_cancel _ _ _ _ _ _ q1115 q71 (Int.negSucc 1) (Int.ofNat 1) rfl
   have q1117 := Oom.fuse_both _ _ _ _ _ _ q1116 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1118 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000) (Int.ofNat 2000000000000000000000000000000000001)
   have q1119 := Oom.fuse_cancel _ _ _ _ _ _ q1118 q40 (Int.negSucc 1999999999999999999) (Int.ofNat 1) rfl
   have q1120 := Oom.fuse_both _ _ _ _ _ _ q1119 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q1121 := Oom.fuse_pos _ _ _ _ _ _ q1120 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q900
   have q1122 := Oom.fuse_pos _ _ _ _ _ _ q1117 rfl rfl rfl true _ q1121 q905
   have q1123 := Oom.fuse_cancel _ _ _ _ _ _ q1060 q1064 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1124 := Oom.fuse_both _ _ _ _ _ _ q1123 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1125 := Oom.fuse_neg _ _ _ _ _ _ q1124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1122
   have q1126 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1071 q1113 q1125)
   have q1127 := Oom.fuse_cancel _ _ _ _ _ _ q65 q71 (Int.negSucc 1) (Int.ofNat 2) rfl
   have q1128 := Oom.fuse_cancel _ _ _ _ _ _ q1127 q1064 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1129 := Oom.fuse_both _ _ _ _ _ _ q1128 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1130 := Oom.fuse_pos _ _ _ _ _ _ q1129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1126
   have q1131 := Oom.fuse_neg _ _ _ _ _ _ q1067 rfl rfl rfl false false q1130
   have q1132 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1046 (Oom.dot (Int.ofNat 1) q1064 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1041 _ (@Oom.eq_le q1041 _ (@Nat.card_prod _ _))) q1131
   have q1133 := Oom.fuse_cancel _ _ _ _ _ _ q1127 q1046 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1134 := Oom.fuse_both _ _ _ _ _ _ q1133 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1135 := Oom.fuse_pos _ _ _ _ _ _ q1134 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1132)
   have q1136 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin (spool f)))
   have q1137 := Oom.fuse_right _ _ _ _ _ _ q59 q71 (Int.ofNat 1000) (Int.negSucc 999) rfl
   have q1138 := Oom.fuse_right _ _ _ _ _ _ q1137 q155 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q1139 := Oom.fuse_right _ _ _ _ _ _ q1138 q549 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1140 := Oom.fuse_left _ _ _ _ _ _ q1139 (Oom.L (spool f)) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1141 := Oom.fuse_cancel _ _ _ _ _ _ q1140 q1045 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1142 := Oom.fuse_both _ _ _ _ _ _ q1141 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1143 := Oom.fuse_cancel _ _ _ _ _ _ q65 q71 (Int.negSucc 999) (Int.ofNat 1000) rfl
   have q1144 := Oom.fuse_cancel _ _ _ _ _ _ q1143 q155 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1145 := Oom.fuse_cancel _ _ _ _ _ _ q1144 q549 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1146 := Oom.fuse_cancel _ _ _ _ _ _ q1145 (Oom.L (spool f)) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1147 := Oom.fuse_both _ _ _ _ _ _ q1146 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q1149 := c.r0 ^ shield 1000
   let q1150 := f.w * q1149
   let q1151 := Oom.L q1150
   let q1152 := Oom.L q1149
   let q1153 := Oom.L f.w
   have q1156 := fun (q1148 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1151 (Oom.dot (Int.ofNat 1) q1152 (Oom.dot (Int.ofNat 1) q1153 Oom.dotZ))))) (q1154 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1151 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1150)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1151 _ _ _ (@Oom.Order.step _ _ q1153 q1152 _ _ rfl) rfl) q1148) q1154
   have q1157 := Oom.fuse_left _ _ _ _ _ _ q1139 q1153 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1158 := Oom.fuse_left _ _ _ _ _ _ q1157 q1152 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1159 := Oom.fuse_cancel _ _ _ _ _ _ q1158 q1151 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1160 := Oom.fuse_both _ _ _ _ _ _ q1159 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1161 := Oom.fuse_left _ _ _ _ _ _ q1143 q155 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1162 := Oom.fuse_left _ _ _ _ _ _ q1161 q549 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1163 := Oom.fuse_left _ _ _ _ _ _ q1162 q1153 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1164 := Oom.fuse_cancel _ _ _ _ _ _ q1163 q1152 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1165 := Oom.fuse_both _ _ _ _ _ _ q1164 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1166 := Oom.fuse_cancel _ _ _ _ _ _ q65 q155 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1167 := Oom.fuse_cancel _ _ _ _ _ _ q1166 q549 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1168 := Oom.fuse_cancel _ _ _ _ _ _ q1167 q1153 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1169 := Oom.fuse_both _ _ _ _ _ _ q1168 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1170 := Oom.fuse_right _ _ _ _ _ _ q59 q155 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q1171 := Oom.fuse_right _ _ _ _ _ _ q1170 q549 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q1172 := c.s ^ shield 104
   let q1173 := f.d * q1172
   let q1174 := Oom.L q1173
   have q1175 := Oom.fuse_left _ _ _ _ _ _ q1171 q1174 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1176 := Oom.fuse_cancel _ _ _ _ _ _ q1175 q1153 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1177 := Oom.fuse_both _ _ _ _ _ _ q1176 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q1179 := Oom.L q1172
   let q1181 := Oom.dot (Int.negSucc 0) q1174 Oom.dotZ
   have q1183 := fun (q1178 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1174 (Oom.dot (Int.ofNat 1) q1179 (Oom.dot (Int.ofNat 1) q628 Oom.dotZ))))) (q1180 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU q1181)) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q1173)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1174 _ _ _ (@Oom.Order.step _ _ q628 q1179 _ _ rfl) rfl) q1178) q1180
   have q1184 := Oom.fuse_left _ _ _ _ _ _ q1171 q628 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1185 := Oom.fuse_left _ _ _ _ _ _ q1184 q1179 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1186 := Oom.fuse_cancel _ _ _ _ _ _ q1185 q1174 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1187 := Oom.fuse_both _ _ _ _ _ _ q1186 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1188 := Oom.fuse_left _ _ _ _ _ _ q1166 q549 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1189 := Oom.fuse_left _ _ _ _ _ _ q1188 q628 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1190 := Oom.fuse_cancel _ _ _ _ _ _ q1189 q1179 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1191 := Oom.fuse_both _ _ _ _ _ _ q1190 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1192 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q1172) _ (shield_eq 104) (@Eq.refl Bool true)
   have q1193 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 104)
   have q1194 := Oom.fuse_right _ _ _ _ _ _ q1193 q155 (Int.ofNat 104) (Int.negSucc 0) rfl
   have q1195 := Oom.fuse_left _ _ _ _ _ _ q1194 q598 (Int.ofNat 104) (Int.ofNat 1) rfl
   have q1196 := Oom.fuse_cancel _ _ _ _ _ _ q1195 q1179 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1197 := Oom.fuse_both _ _ _ _ _ _ q1196 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1198 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
   have q1199 := Oom.fuse_right _ _ _ _ _ _ q59 q155 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1200 := Oom.fuse_left _ _ _ _ _ _ q1199 q613 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1201 := Oom.fuse_cancel _ _ _ _ _ _ q1200 q598 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1202 := Oom.fuse_both _ _ _ _ _ _ q1201 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1203 := Oom.fuse_cancel _ _ _ _ _ _ q65 q155 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1204 := Oom.fuse_cancel _ _ _ _ _ _ q1203 q613 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1205 := Oom.fuse_both _ _ _ _ _ _ q1204 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1206 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
   have q1207 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q613 (Oom.dot (Int.ofNat 1) q155 Oom.dotZ))) q1206
   have q1208 := Oom.fuse_pos _ _ _ _ _ _ q1205 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1207
   have q1209 := Oom.fuse_neg _ _ _ _ _ _ q1202 rfl rfl rfl false false q1208
   have q1210 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q598 (Oom.dot (Int.ofNat 1) q613 Oom.dotZ)))) _ q1198 q1209
   have q1211 := Oom.fuse_cancel _ _ _ _ _ _ q1203 q598 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1212 := Oom.fuse_both _ _ _ _ _ _ q1211 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1213 := Oom.fuse_pos _ _ _ _ _ _ q1212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1210)
   have q1214 := Oom.fuse_neg _ _ _ _ _ _ q1197 rfl rfl rfl false false q1213
   have q1215 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104) (Int.ofNat 1)
   have q1216 := Oom.fuse_right _ _ _ _ _ _ q1215 q101 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999) rfl
   have q1217 := Oom.fuse_cancel _ _ _ _ _ _ q1216 q155 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q1218 := Oom.fuse_both _ _ _ _ _ _ q1217 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1219 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000) (Int.ofNat 1)
   have q1220 := Oom.fuse_right _ _ _ _ _ _ q1219 q71 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
   have q1221 := Oom.fuse_cancel _ _ _ _ _ _ q1220 q101 (Int.negSucc 103999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1222 := Oom.fuse_both _ _ _ _ _ _ q1221 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1223 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q1224 := @Eq.refl ℤ (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999)
   have q1225 := Oom.fuse_right _ _ _ _ _ _ q1223 q40 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) q1224
   have q1226 := Oom.fuse_cancel _ _ _ _ _ _ q1225 q71 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1227 := Oom.fuse_both _ _ _ _ _ _ q1226 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1228 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q1229 := Oom.fuse_cancel _ _ _ _ _ _ q1228 q40 (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1230 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q1231 := Oom.fuse_both _ _ _ _ _ _ q1229 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1230
   have q1232 := Oom.fuse_pos _ _ _ _ _ _ q1231 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q900
   have q1233 := Oom.fuse_pos _ _ _ _ _ _ q1227 rfl rfl rfl true _ q1232 q905
   have q1234 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q120 q153)
   have q1235 := Oom.fuse_pos _ _ _ _ _ _ q1222 rfl rfl rfl true _ q1233 q1234
   have q1236 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q173 q183)
   have q1237 := Oom.fuse_pos _ _ _ _ _ _ q1218 rfl rfl rfl true _ q1235 q1236
   have q1238 := Oom.fuse_cancel _ _ _ _ _ _ q1170 q1179 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1239 := Oom.fuse_both _ _ _ _ _ _ q1238 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1240 := Oom.fuse_neg _ _ _ _ _ _ q1239 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1237
   let q1241 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1179 Oom.dotZ)
   have q1242 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1179 (Oom.dot (Int.ofNat 104) q598 Oom.dotZ)))) (Oom.Miss false q1241) _ q1192 q1214 q1240
   have q1243 := Oom.fuse_pos _ _ _ _ _ _ q1191 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q650 q628 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ q656)) (Oom.FM.Forward.toHolds _ _ q1242)
   have q1244 := Oom.fuse_neg _ _ _ _ _ _ q1187 rfl rfl rfl false false q1243
   have q1245 := Oom.fuse_left _ _ _ _ _ _ q65 q155 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1246 := Oom.fuse_cancel _ _ _ _ _ _ q1245 q549 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1247 := Oom.fuse_both _ _ _ _ _ _ q1246 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1248 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor f.bits)
   have q1249 := Oom.fuse_pos _ _ _ _ _ _ q1247 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1237 q1248
   have q1250 := Oom.fuse_cancel _ _ _ _ _ _ q1171 q1174 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1251 := Oom.fuse_both _ _ _ _ _ _ q1250 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1252 := Oom.fuse_neg _ _ _ _ _ _ q1251 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1249
   have q1253 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1183 q1244 q1252)
   have q1254 := Oom.fuse_cancel _ _ _ _ _ _ q1167 q1174 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1255 := Oom.fuse_both _ _ _ _ _ _ q1254 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1256 := Oom.fuse_pos _ _ _ _ _ _ q1255 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1253
   have q1257 := Oom.fuse_neg _ _ _ _ _ _ q1177 rfl rfl rfl false false q1256
   have q1258 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1153 (Oom.dot (Int.ofNat 1) q1174 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Focus.w_eq c f))) q1257
   have q1259 := Oom.fuse_pos _ _ _ _ _ _ q1169 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1258)
   have q1260 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q1149) _ (shield_eq 1000) (@Eq.refl Bool true)
   have q1261 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000)
   have q1262 := Oom.fuse_right _ _ _ _ _ _ q1261 q71 (Int.ofNat 1000) (Int.negSucc 0) rfl
   have q1263 := Oom.fuse_left _ _ _ _ _ _ q1262 q882 (Int.ofNat 1000) (Int.ofNat 1) rfl
   have q1264 := Oom.fuse_cancel _ _ _ _ _ _ q1263 q1152 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1265 := Oom.fuse_both _ _ _ _ _ _ q1264 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1266 := Oom.fuse_neg _ _ _ _ _ _ q1265 rfl rfl rfl false false q894
   have q1267 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000) (Int.ofNat 1)
   have q1268 := Oom.fuse_right _ _ _ _ _ _ q1267 q40 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999) rfl
   have q1269 := Oom.fuse_cancel _ _ _ _ _ _ q1268 q71 (Int.negSucc 999) (Int.ofNat 1) rfl
   have q1270 := Oom.fuse_both _ _ _ _ _ _ q1269 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1271 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000) (Int.ofNat 1000000000000000000000000000000000000001)
   have q1272 := Oom.fuse_cancel _ _ _ _ _ _ q1271 q40 (Int.negSucc 999999999999999999999) (Int.ofNat 1) rfl
   have q1273 := Oom.fuse_both _ _ _ _ _ _ q1272 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q1274 := Oom.fuse_pos _ _ _ _ _ _ q1273 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q900
   have q1275 := Oom.fuse_pos _ _ _ _ _ _ q1270 rfl rfl rfl true _ q1274 q905
   have q1276 := Oom.fuse_cancel _ _ _ _ _ _ q1137 q1152 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1277 := Oom.fuse_both _ _ _ _ _ _ q1276 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1278 := Oom.fuse_neg _ _ _ _ _ _ q1277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1275
   have q1279 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1152 (Oom.dot (Int.ofNat 1000) q882 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1152 Oom.dotZ))) _ q1260 q1266 q1278
   have q1280 := Oom.fuse_pos _ _ _ _ _ _ q1165 rfl rfl rfl true _ q1259 (Oom.FM.Forward.toHolds _ _ q1279)
   have q1281 := Oom.fuse_neg _ _ _ _ _ _ q1160 rfl rfl rfl false false q1280
   have q1282 := Oom.fuse_left _ _ _ _ _ _ q65 q71 (Int.negSucc 999) (Int.negSucc 999) rfl
   have q1283 := Oom.fuse_left _ _ _ _ _ _ q1282 q155 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1284 := Oom.fuse_cancel _ _ _ _ _ _ q1283 q549 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1285 := Oom.fuse_both _ _ _ _ _ _ q1284 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1286 := Oom.fuse_left _ _ _ _ _ _ q1215 q71 (Int.negSucc 999) (Int.negSucc 999) rfl
   have q1287 := Oom.fuse_right _ _ _ _ _ _ q1286 q101 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999) rfl
   have q1288 := Oom.fuse_cancel _ _ _ _ _ _ q1287 q155 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q1289 := Oom.fuse_both _ _ _ _ _ _ q1288 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1290 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001000) (Int.ofNat 1)
   have q1291 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000999999999999999999999)
   have q1292 := Oom.fuse_right _ _ _ _ _ _ q1290 q40 (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000000999999999999999999999) q1291
   have q1293 := Oom.fuse_cancel _ _ _ _ _ _ q1292 q71 (Int.negSucc 104000000000000000000000000000000000000000000000000000999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1294 := Oom.fuse_both _ _ _ _ _ _ q1293 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1295 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001000000000000000000000) (Int.ofNat 104000000000000000000000000000000000000000000000000001000000000000000000000000000000000000001)
   have q1296 := Oom.fuse_cancel _ _ _ _ _ _ q1295 q40 (Int.negSucc 104000000000000000000000000000000000000000000000000000999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1297 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000)
   have q1298 := Oom.fuse_both _ _ _ _ _ _ q1296 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1297
   have q1299 := Oom.fuse_pos _ _ _ _ _ _ q1298 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q900
   have q1300 := Oom.fuse_pos _ _ _ _ _ _ q1294 rfl rfl rfl true _ q1299 q905
   have q1301 := Oom.fuse_both _ _ _ _ _ _ q1219 q71 (Int.negSucc 999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000000999) rfl
   have q1302 := Oom.fuse_cancel _ _ _ _ _ _ q1301 q101 (Int.negSucc 103999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1303 := Oom.fuse_both _ _ _ _ _ _ q1302 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1304 := Oom.fuse_pos _ _ _ _ _ _ q1303 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1300 q1234
   have q1305 := Oom.fuse_pos _ _ _ _ _ _ q1289 rfl rfl rfl true _ q1304 q1236
   have q1306 := Oom.fuse_pos _ _ _ _ _ _ q1285 rfl rfl rfl true _ q1305 q1248
   have q1307 := Oom.fuse_cancel _ _ _ _ _ _ q1139 q1151 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1308 := Oom.fuse_both _ _ _ _ _ _ q1307 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1309 := Oom.fuse_neg _ _ _ _ _ _ q1308 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1306
   have q1310 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1156 q1281 q1309)
   have q1311 := Oom.fuse_cancel _ _ _ _ _ _ q1145 q1151 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1312 := Oom.fuse_both _ _ _ _ _ _ q1311 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1313 := Oom.fuse_pos _ _ _ _ _ _ q1312 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1310
   have q1314 := Oom.fuse_left _ _ _ _ _ _ q1139 q1151 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1315 := Oom.fuse_cancel _ _ _ _ _ _ q1314 (Oom.L (spool f)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1316 := Oom.fuse_both _ _ _ _ _ _ q1315 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1317 := Oom.fuse_neg _ _ _ _ _ _ q1316 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1313
   have q1318 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (spool f)) (Oom.dot (Int.ofNat 1) q1151 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q1317
   have q1319 := Oom.fuse_pos _ _ _ _ _ _ q1147 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1318)
   have q1320 := Oom.fuse_neg _ _ _ _ _ _ q1142 rfl rfl rfl false false q1319
   have q1321 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1045 (Oom.dot (Int.ofNat 1) (Oom.L (spool f)) Oom.dotZ)))) _ q1136 q1320
   have q1322 := Oom.fuse_pos _ _ _ _ _ _ q1059 rfl rfl rfl true _ q1135 (Oom.FM.Forward.toHolds _ _ q1321)
   have q1323 := Oom.fuse_neg _ _ _ _ _ _ q1053 rfl rfl rfl false false q1322
   have q1324 := Oom.fuse_left _ _ _ _ _ _ q65 q71 (Int.negSucc 1001) (Int.negSucc 1001) rfl
   have q1325 := Oom.fuse_left _ _ _ _ _ _ q1324 q155 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1326 := Oom.fuse_cancel _ _ _ _ _ _ q1325 q549 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1327 := Oom.fuse_both _ _ _ _ _ _ q1326 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1328 := Oom.fuse_left _ _ _ _ _ _ q1215 q71 (Int.negSucc 1001) (Int.negSucc 1001) rfl
   have q1329 := Oom.fuse_right _ _ _ _ _ _ q1328 q101 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999) rfl
   have q1330 := Oom.fuse_cancel _ _ _ _ _ _ q1329 q155 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q1331 := Oom.fuse_both _ _ _ _ _ _ q1330 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1332 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001002) (Int.ofNat 1)
   have q1333 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000001001999999999999999999)
   have q1334 := Oom.fuse_right _ _ _ _ _ _ q1332 q40 (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000001001999999999999999999) q1333
   have q1335 := Oom.fuse_cancel _ _ _ _ _ _ q1334 q71 (Int.negSucc 104000000000000000000000000000000000000000000000000001001) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1336 := Oom.fuse_both _ _ _ _ _ _ q1335 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1337 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001002000000000000000000) (Int.ofNat 104000000000000000000000000000000000000000000000000001002000000000000000000000000000000000001)
   have q1338 := Oom.fuse_cancel _ _ _ _ _ _ q1337 q40 (Int.negSucc 104000000000000000000000000000000000000000000000000001001999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1339 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000001002000000000000000000000000000000000000)
   have q1340 := Oom.fuse_both _ _ _ _ _ _ q1338 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1339
   have q1341 := Oom.fuse_pos _ _ _ _ _ _ q1340 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q900
   have q1342 := Oom.fuse_pos _ _ _ _ _ _ q1336 rfl rfl rfl true _ q1341 q905
   have q1343 := Oom.fuse_both _ _ _ _ _ _ q1219 q71 (Int.negSucc 1001) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000001001) rfl
   have q1344 := Oom.fuse_cancel _ _ _ _ _ _ q1343 q101 (Int.negSucc 103999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1345 := Oom.fuse_both _ _ _ _ _ _ q1344 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1346 := Oom.fuse_pos _ _ _ _ _ _ q1345 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1342 q1234
   have q1347 := Oom.fuse_pos _ _ _ _ _ _ q1331 rfl rfl rfl true _ q1346 q1236
   have q1348 := Oom.fuse_pos _ _ _ _ _ _ q1327 rfl rfl rfl true _ q1347 q1248
   have q1349 := Oom.fuse_cancel _ _ _ _ _ _ q1029 q1044 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1350 := Oom.fuse_both _ _ _ _ _ _ q1349 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1351 := Oom.fuse_neg _ _ _ _ _ _ q1350 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1348
   have q1352 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1049 q1323 q1351)
   have q1353 := Oom.fuse_cancel _ _ _ _ _ _ q1036 q1044 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1354 := Oom.fuse_both _ _ _ _ _ _ q1353 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1355 := Oom.fuse_pos _ _ _ _ _ _ q1354 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1352
   have q1356 := Oom.fuse_left _ _ _ _ _ _ q1029 q1044 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1357 := Oom.fuse_cancel _ _ _ _ _ _ q1356 q1023 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1358 := Oom.fuse_both _ _ _ _ _ _ q1357 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1359 := Oom.fuse_neg _ _ _ _ _ _ q1358 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1355
   have q1360 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1023 (Oom.dot (Int.ofNat 1) q1044 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q6 _ (@Oom.eq_le q6 _ (@Nat.card_prod _ _))) q1359
   have q1361 := Oom.fuse_pos _ _ _ _ _ _ q1039 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q65 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 4096 rfl 12 (@Eq.refl Bool true)))) (Oom.FM.Forward.toHolds _ _ q1360)
   have q1362 := Oom.fuse_neg _ _ _ _ _ _ q1033 rfl rfl rfl false false q1361
   have q1363 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000001002000000000000000000) (Int.ofNat 104000000000000000000000000000000000000000000000000001002000000000000000000000000000000000013)
   have q1364 := Oom.fuse_cancel _ _ _ _ _ _ q1363 q40 (Int.negSucc 104000000000000000000000000000000000000000000000000001001999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1365 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000001002000000000000000000000000000000000012)
   have q1366 := Oom.fuse_both _ _ _ _ _ _ q1364 Oom.dotU (Int.negSucc 12) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1365
   have q1367 := Oom.fuse_pos _ _ _ _ _ _ q1366 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q900
   have q1368 := Oom.fuse_both _ _ _ _ _ _ q1335 Oom.dotU (Int.negSucc 12) (Int.ofNat 0) (Int.negSucc 12) rfl
   have q1369 := Oom.fuse_pos _ _ _ _ _ _ q1368 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1367 q905
   have q1370 := Oom.fuse_both _ _ _ _ _ _ q1344 Oom.dotU (Int.negSucc 12) (Int.ofNat 0) (Int.negSucc 12) rfl
   have q1371 := Oom.fuse_pos _ _ _ _ _ _ q1370 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1369 q1234
   have q1372 := Oom.fuse_both _ _ _ _ _ _ q1330 Oom.dotU (Int.negSucc 12) (Int.ofNat 0) (Int.negSucc 12) rfl
   have q1373 := Oom.fuse_pos _ _ _ _ _ _ q1372 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1371 q1236
   have q1374 := Oom.fuse_both _ _ _ _ _ _ q1326 Oom.dotU (Int.negSucc 12) (Int.ofNat 0) (Int.negSucc 12) rfl
   have q1375 := Oom.fuse_pos _ _ _ _ _ _ q1374 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1373 q1248
   have q1376 := Oom.fuse_cancel _ _ _ _ _ _ q1029 q985 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1377 := Oom.fuse_both _ _ _ _ _ _ q1376 Oom.dotU (Int.negSucc 0) (Int.ofNat 12) (Int.negSucc 12) (@Eq.refl ℤ (Int.negSucc 12))
   have q1378 := Oom.fuse_neg _ _ _ _ _ _ q1377 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1375
   let q1381 := Oom.dot (Int.ofNat 7) Oom.dotU q799
   let q1382 := Oom.dot (Int.ofNat 1) (Oom.L 1) q799
   let q1383 := Oom.dot (Int.ofNat 8) Oom.dotU q1382
   let q1384 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) q988)
   have q1399 := Oom.fuse_left _ _ _ _ _ _ q569 q155 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1400 := Oom.fuse_left _ _ _ _ _ _ q1399 q549 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1401 := Oom.fuse_left _ _ _ _ _ _ q1400 q795 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1402 := Oom.fuse_cancel _ _ _ _ _ _ q1401 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1403 := Oom.fuse_both _ _ _ _ _ _ q1402 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) rfl
   have q1405 := Oom.fuse_left _ _ _ _ _ _ q1401 q985 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1406 := Oom.fuse_cancel _ _ _ _ _ _ q1405 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1407 := Oom.fuse_both _ _ _ _ _ _ q1406 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) rfl
   have q1411 := fun (q1379 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) → False)
     (q1380 : Oom.Miss true q708 → Oom.Miss true q750 → Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q1381 → Oom.Miss true q1383 → Oom.Miss true q802 → Oom.Miss true q804 → Oom.Miss true q1384 → Oom.Miss true q989 → False)
     (q1385 : Oom.Miss true q708) (q1386 : Oom.Miss true q750) (q1387 : Oom.Miss true q437) (q1388 : Oom.Miss true q439) (q1389 : Oom.Miss true q553) (q1390 : Oom.Miss true q800) (q1391 : Oom.Miss true q802) (q1392 : Oom.Miss true q804)
     (q1393 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU q988)) (q1394 : Oom.Miss true q989) => have q1396 := (fun (q1395 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) => q1379 q1395 :);
     have q1398 := (Oom.weaken true true (Int.ofNat 7) (Int.ofNat 8) q799 rfl q1390 :); have q1410 := (fun (q1397 : Oom.Holds false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ))) =>
     have q1404 := (Oom.fuse_pos _ _ _ _ _ _ q1403 rfl rfl rfl true _ q1390 q1397 :); have q1408 := (Oom.fuse_pos _ _ _ _ _ _ q1407 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1393 q1397 :);
     (q1380 q1385 q1386 q1387 q1388 q1389 q1398 q1404 q1391 q1392 q1408 q1394 :) :); (Oom.pivot _ _ q1396 q1410 :)
   have q1412 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
   let q1414 := Nat.clog 2 q1041
   let q1415 := Oom.L q1414
   let q1416 := Oom.dot (Int.ofNat 1) q746 Oom.dotZ
   let q1417 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1415 q1416)
   let q1419 := Oom.dot (Int.negSucc 15) Oom.dotU (Oom.dot (Int.ofNat 1) q1415 q749)
   have q1434 := Oom.fuse_left _ _ _ _ _ _ q65 q101 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1435 := Oom.fuse_left _ _ _ _ _ _ q1434 q659 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1436 := Oom.fuse_right _ _ _ _ _ _ q1435 q746 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1437 := Oom.fuse_cancel _ _ _ _ _ _ q1436 q1415 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1438 := Oom.fuse_both _ _ _ _ _ _ q1437 Oom.dotU (Int.negSucc 15) (Int.ofNat 1) (Int.negSucc 14) rfl
   have q1443 := fun (q1413 : Oom.Miss false q1417 → False)
     (q1418 : Oom.Miss true q708 → Oom.Miss true q1419 → Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q1381 → Oom.Miss true q1383 → Oom.Miss true q802 → Oom.Miss true q804 → Oom.Miss true q1384 → Oom.Miss true q989 → Oom.Miss true q750 → False)
     (q1420 : Oom.Miss true q708) (q1421 : Oom.Miss true q750) (q1422 : Oom.Miss true q437) (q1423 : Oom.Miss true q439) (q1424 : Oom.Miss true q553) (q1425 : Oom.Miss true q1381) (q1426 : Oom.Miss true q1383) (q1427 : Oom.Miss true q802)
     (q1428 : Oom.Miss true q804) (q1429 : Oom.Miss true q1384) (q1430 : Oom.Miss true q989) => have q1432 := (fun (q1431 : Oom.Miss false q1417) => q1413 q1431 :); have q1439 := (Oom.weaken true true (Int.negSucc 14) (Int.negSucc 4)
     (Oom.dot (Int.ofNat 1) q746 q749) rfl q1421 :); have q1442 := (fun (q1433 : Oom.Holds false q1417) => have q1440 := (Oom.fuse_pos _ _ _ _ _ _ q1438 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1439 q1433 :);
     (q1418 q1420 q1440 q1422 q1423 q1424 q1425 q1426 q1427 q1428 q1429 q1430 q1421 :) :); (Oom.pivot _ _ q1432 q1442 :)
   have q1444 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (Nat.card_prod (Fin q5) g.F.Site))
   have q1445 := Oom.fuse_right _ _ _ _ _ _ q59 q746 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q1446 := Oom.L (Nat.clog 2 q1063)
   have q1447 := Oom.fuse_left _ _ _ _ _ _ q1445 q1446 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1448 := Oom.fuse_cancel _ _ _ _ _ _ q1447 q1415 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1449 := Oom.fuse_both _ _ _ _ _ _ q1448 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1450 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 q1061 + Nat.clog 2 q1062))
   have q1451 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (@Base.P_m c.k c.M g.toBase))
   have q1452 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (@P_upper c g))
   have q1453 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
   have q1454 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.R0))
   have q1455 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (2 ^ c.R0))) q1416) :) q1454
   have q1456 := Oom.fuse_cancel _ _ _ _ _ _ q65 q746 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1457 := Oom.fuse_cancel _ _ _ _ _ _ q1456 (Oom.L (Nat.clog 2 (2 ^ c.R0)) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1458 := Oom.fuse_both _ _ _ _ _ _ q1457 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1459 := Oom.fuse_pos _ _ _ _ _ _ q1458 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1455
   let q1460 := Nat.clog 2 c.r0
   have q1461 := Oom.fuse_left _ _ _ _ _ _ q1445 (Oom.L (Nat.clog 2 (2 ^ c.R0)) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1462 := Oom.fuse_cancel _ _ _ _ _ _ q1461 (Oom.L q1460) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1463 := Oom.fuse_both _ _ _ _ _ _ q1462 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1464 := Oom.fuse_neg _ _ _ _ _ _ q1463 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1459
   have q1465 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q1460) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (2 ^ c.R0))) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ q1453) q1464
   have q1466 := Oom.fuse_cancel _ _ _ _ _ _ q1456 (Oom.L q1460) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1467 := Oom.fuse_both _ _ _ _ _ _ q1466 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1468 := Oom.fuse_pos _ _ _ _ _ _ q1467 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1465)
   have q1469 := Oom.fuse_left _ _ _ _ _ _ q1445 (Oom.L q1460) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1470 := Oom.fuse_cancel _ _ _ _ _ _ q1469 (Oom.L (Nat.clog 2 q1083)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1471 := Oom.fuse_both _ _ _ _ _ _ q1470 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1472 := Oom.fuse_neg _ _ _ _ _ _ q1471 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1468
   let q1473 := Oom.dot (Int.ofNat 1) (Oom.L q1460) Oom.dotZ
   have q1474 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q1083)) q1473))) _ q1452 q1472
   have q1475 := Oom.fuse_cancel _ _ _ _ _ _ q1456 (Oom.L (Nat.clog 2 q1083)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1476 := Oom.fuse_both _ _ _ _ _ _ q1475 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1477 := Oom.fuse_pos _ _ _ _ _ _ q1476 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1474)
   have q1478 := Oom.fuse_left _ _ _ _ _ _ q1445 (Oom.L (Nat.clog 2 q1083)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1479 := Oom.fuse_cancel _ _ _ _ _ _ q1478 (Oom.L (Nat.clog 2 q5)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1480 := Oom.fuse_both _ _ _ _ _ _ q1479 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1481 := Oom.fuse_neg _ _ _ _ _ _ q1480 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1477
   let q1482 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q1083)) Oom.dotZ
   have q1483 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q5)) q1482))) _ q1451 q1481
   have q1484 := Oom.fuse_cancel _ _ _ _ _ _ q1456 (Oom.L (Nat.clog 2 q5)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1485 := Oom.fuse_both _ _ _ _ _ _ q1484 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1486 := Oom.fuse_pos _ _ _ _ _ _ q1485 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1483)
   have q1487 := Oom.fuse_left _ _ _ _ _ _ q1445 (Oom.L (Nat.clog 2 q5)) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1488 := Oom.L (Nat.clog 2 q1061)
   have q1489 := Oom.fuse_cancel _ _ _ _ _ _ q1487 q1488 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1490 := Oom.fuse_both _ _ _ _ _ _ q1489 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1491 := Oom.fuse_neg _ _ _ _ _ _ q1490 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1486
   have q1492 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1488 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q5)) Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.Push.cLog q1061 q5
     (Oom.eq_le _ _ (Nat.card_fin q5)))) q1491
   have q1493 := Oom.fuse_cancel _ _ _ _ _ _ q1456 q1488 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1494 := Oom.fuse_both _ _ _ _ _ _ q1493 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1495 := Oom.fuse_pos _ _ _ _ _ _ q1494 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1492)
   have q1496 := Oom.fuse_left _ _ _ _ _ _ q1445 q1488 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1497 := Oom.L (Nat.clog 2 q1061 + Nat.clog 2 q1062)
   have q1498 := Oom.fuse_cancel _ _ _ _ _ _ q1496 q1497 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1499 := Oom.fuse_both _ _ _ _ _ _ q1498 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1500 := Oom.fuse_neg _ _ _ _ _ _ q1499 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1495
   let q1501 := Oom.L (Nat.clog 2 q1062)
   have q1502 := Oom.Push.cLog _ _ (@Base.P_site c.k c.M g.toBase)
   have q1503 := Oom.fuse_cancel _ _ _ _ _ _ q1478 q1501 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1504 := Oom.fuse_both _ _ _ _ _ _ q1503 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1505 := Oom.fuse_neg _ _ _ _ _ _ q1504 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1477
   have q1506 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1501 q1482))) _ (Oom.Laws.L_leRow _ _ q1502) q1505
   have q1507 := Oom.fuse_cancel _ _ _ _ _ _ q1456 q1501 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1508 := Oom.fuse_both _ _ _ _ _ _ q1507 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1509 := Oom.fuse_pos _ _ _ _ _ _ q1508 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1506)
   have q1510 := Oom.fuse_left _ _ _ _ _ _ q1445 q1501 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1511 := Oom.fuse_cancel _ _ _ _ _ _ q1510 q1497 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1512 := Oom.fuse_both _ _ _ _ _ _ q1511 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1513 := Oom.fuse_neg _ _ _ _ _ _ q1512 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1509
   have q1514 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1497 (Oom.dot (Int.ofNat 1) q1488 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1497
     (Oom.dot (Int.ofNat 1) q1501 Oom.dotZ)))) _ (And.left q1450) q1500 q1513
   have q1515 := Oom.fuse_cancel _ _ _ _ _ _ q1456 q1497 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1516 := Oom.fuse_both _ _ _ _ _ _ q1515 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1517 := Oom.fuse_pos _ _ _ _ _ _ q1516 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1514)
   have q1518 := Oom.fuse_left _ _ _ _ _ _ q1445 q1497 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1519 := Oom.fuse_cancel _ _ _ _ _ _ q1518 q1446 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1520 := Oom.fuse_both _ _ _ _ _ _ q1519 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1521 := Oom.fuse_neg _ _ _ _ _ _ q1520 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1517
   have q1522 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1446 (Oom.dot (Int.ofNat 1) q1497 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.mul q1061 q1062)) q1521
   have q1523 := Oom.fuse_cancel _ _ _ _ _ _ q1456 q1446 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1524 := Oom.fuse_both _ _ _ _ _ _ q1523 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1525 := Oom.fuse_pos _ _ _ _ _ _ q1524 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1522)
   have q1526 := Oom.fuse_neg _ _ _ _ _ _ q1449 rfl rfl rfl false false q1525
   have q1527 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1415 (Oom.dot (Int.ofNat 1) q1446 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1444) q1526
   let q1529 := Oom.L (Nat.clog 2 c.h)
   let q1530 := Oom.dot (Int.ofNat 1) q659 (Oom.dot (Int.ofNat 1) q101 Oom.dotZ)
   let q1531 := Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) q1529 q1530)
   have q1548 := Oom.fuse_cancel _ _ _ _ _ _ q65 q101 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1549 := Oom.fuse_cancel _ _ _ _ _ _ q1548 q659 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1550 := Oom.fuse_cancel _ _ _ _ _ _ q1549 q1529 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1551 := Oom.fuse_both _ _ _ _ _ _ q1550 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) rfl
   have q1555 := fun (q1528 : Oom.Miss false q1531 → False) (q1532 : Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU (Oom.dot
     (Int.ofNat 1) q1529 q749)) → Oom.Miss true q708 → Oom.Miss true q1419 → Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q1381 → Oom.Miss true q1383 → Oom.Miss true q802 → Oom.Miss true q804 → Oom.Miss true q1384 → Oom.Miss true q989 → Oom.Miss true q750 → False)
     (q1533 : Oom.Miss true q708) (q1534 : Oom.Miss true q1419) (q1535 : Oom.Miss true q437) (q1536 : Oom.Miss true q439) (q1537 : Oom.Miss true q553) (q1538 : Oom.Miss true q1381) (q1539 : Oom.Miss true q1383) (q1540 : Oom.Miss true q802)
     (q1541 : Oom.Miss true q804) (q1542 : Oom.Miss true q1384) (q1543 : Oom.Miss true q989) (q1544 : Oom.Miss true q750) => have q1546 := (fun (q1545 : Oom.Miss false q1531) => q1528 q1545 :); have q1554 := (fun
     (q1547 : Oom.Holds false q1531) => have q1552 := (Oom.fuse_pos _ _ _ _ _ _ q1551 rfl rfl rfl true _ Oom.miss_zero q1547 :); (q1532 q1552 q1533 q1534 q1535 q1536 q1537 q1538 q1539 q1540 q1541 q1542 q1543 q1544 :) :);
     (Oom.pivot _ _ q1546 q1554 :)
   have q1556 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.h_eq c)))
   have q1557 := Oom.fuse_right _ _ _ _ _ _ q59 q101 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1558 := Oom.fuse_right _ _ _ _ _ _ q1557 q659 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q1559 := Oom.L (Nat.clog 2 (c.p ^ shield 10000))
   have q1560 := Oom.fuse_left _ _ _ _ _ _ q1558 q1559 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1561 := Oom.fuse_cancel _ _ _ _ _ _ q1560 q1529 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1562 := Oom.fuse_both _ _ _ _ _ _ q1561 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) rfl
   let q1564 := Oom.L (Nat.clog 2 c.p * shield 10000)
   let q1565 := Oom.L (Nat.clog 2 c.p)
   have q1568 := fun (q1563 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1564 (Oom.dot (Int.ofNat 1) (Oom.L (shield 10000)) (Oom.dot (Int.ofNat 1) q1565 Oom.dotZ))))) (q1566 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1564 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1564 _ _ _ (@Oom.Order.step _ _ q1565 _ _ _ rfl) rfl) q1563) q1566
   have q1569 := Oom.fuse_left _ _ _ _ _ _ q1558 q1565 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1570 := Oom.fuse_left _ _ _ _ _ _ q1569 (Oom.L (shield 10000)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1571 := Oom.fuse_cancel _ _ _ _ _ _ q1570 q1564 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1572 := Oom.fuse_both _ _ _ _ _ _ q1571 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
   have q1573 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.p_eq c)))
   have q1574 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dp))
   have q1575 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.dp_eq c))
   let q1577 := Oom.L (c.M * c.S)
   let q1578 := Oom.L c.S
   have q1580 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.M * c.S))
   have q1582 := fun (q1576 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1577 (Oom.dot (Int.ofNat 1) q1578 (Oom.dot (Int.ofNat 1) q659 Oom.dotZ))))) (q1579 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1577 Oom.dotZ))) => And.left q1580 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1577 _ _ _ (@Oom.Order.step _ _ q659 q1578 _ _ rfl) rfl) q1576) q1579
   have q1583 := Oom.fuse_cancel _ _ _ _ _ _ q1557 q659 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1584 := Oom.fuse_left _ _ _ _ _ _ q1583 q1578 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1585 := Oom.fuse_cancel _ _ _ _ _ _ q1584 q1577 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1586 := Oom.fuse_both _ _ _ _ _ _ q1585 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1587 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.S_eq c))
   have q1588 := Oom.fuse_left _ _ _ _ _ _ q1557 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1589 := Oom.fuse_cancel _ _ _ _ _ _ q1588 q1578 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1590 := Oom.fuse_both _ _ _ _ _ _ q1589 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1591 := Oom.fuse_cancel _ _ _ _ _ _ q1548 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1592 := Oom.fuse_both _ _ _ _ _ _ q1591 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1593 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dS :))
   have q1594 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dS)) (Oom.dot (Int.ofNat 1) q101 Oom.dotZ)) :) q1593
   have q1595 := Oom.fuse_pos _ _ _ _ _ _ q1592 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1594
   have q1596 := Oom.fuse_neg _ _ _ _ _ _ q1590 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1595
   have q1597 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1578 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dS)) Oom.dotZ))) :) _ q1587 q1596
   have q1598 := Oom.fuse_cancel _ _ _ _ _ _ q1548 q1578 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1599 := Oom.fuse_both _ _ _ _ _ _ q1598 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1600 := Oom.fuse_pos _ _ _ _ _ _ q1599 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1597)
   have q1601 := Oom.fuse_neg _ _ _ _ _ _ q1586 rfl rfl rfl false false q1600
   have q1602 := Oom.fuse_cancel _ _ _ _ _ _ q1434 q659 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1603 := Oom.fuse_both _ _ _ _ _ _ q1602 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) rfl
   have q1604 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20)
   have q1605 := Oom.fuse_right _ _ _ _ _ _ q1604 q71 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 49999999999999999999999999999999999) rfl
   have q1606 := Oom.fuse_cancel _ _ _ _ _ _ q1605 q101 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1607 := Oom.fuse_both _ _ _ _ _ _ q1606 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 59))
   have q1608 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000) (Int.ofNat 1)
   have q1609 := Oom.fuse_right _ _ _ _ _ _ q1608 q40 (Int.negSucc 999999999999999999) (Int.negSucc 49999999999999999999999999999999999999999999999999999) rfl
   have q1610 := Oom.fuse_cancel _ _ _ _ _ _ q1609 q71 (Int.negSucc 49999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1611 := Oom.fuse_both _ _ _ _ _ _ q1610 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q1612 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000000000000000000000) (Int.ofNat 50000000000000000000000000000000000000000000000000000000000000000000003)
   have q1613 := Oom.fuse_cancel _ _ _ _ _ _ q1612 q40 (Int.negSucc 49999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1614 := @Eq.refl ℤ (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000002)
   have q1615 := Oom.fuse_both _ _ _ _ _ _ q1613 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1614
   have q1616 := Oom.fuse_pos _ _ _ _ _ _ q1615 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q900
   have q1617 := Oom.fuse_pos _ _ _ _ _ _ q1611 rfl rfl rfl true _ q1616 q905
   have q1618 := Oom.fuse_pos _ _ _ _ _ _ q1607 rfl rfl rfl true _ q1617 q1234
   have q1619 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q735 q744)
   have q1620 := Oom.fuse_pos _ _ _ _ _ _ q1603 rfl rfl rfl true _ q1618 q1619
   have q1621 := Oom.fuse_cancel _ _ _ _ _ _ q1558 q1577 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1622 := Oom.fuse_both _ _ _ _ _ _ q1621 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1623 := Oom.fuse_neg _ _ _ _ _ _ q1622 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1620
   have q1624 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1582 q1601 q1623)
   have q1625 := Oom.fuse_cancel _ _ _ _ _ _ q1549 q1577 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1626 := Oom.fuse_both _ _ _ _ _ _ q1625 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1627 := Oom.fuse_pos _ _ _ _ _ _ q1626 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1624
   have q1628 := Oom.fuse_left _ _ _ _ _ _ q1558 q1577 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1629 := Oom.fuse_cancel _ _ _ _ _ _ q1628 (Oom.L c.dp) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1630 := Oom.fuse_both _ _ _ _ _ _ q1629 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1631 := Oom.fuse_neg _ _ _ _ _ _ q1630 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1627
   have q1632 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dp) (Oom.dot (Int.ofNat 1) q1577 Oom.dotZ)))) _ q1575 q1631
   have q1633 := Oom.fuse_cancel _ _ _ _ _ _ q1549 (Oom.L c.dp) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1634 := Oom.fuse_both _ _ _ _ _ _ q1633 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1635 := Oom.fuse_pos _ _ _ _ _ _ q1634 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1632)
   have q1636 := Oom.fuse_left _ _ _ _ _ _ q1558 (Oom.L c.dp) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1637 := Oom.L (Nat.clog 2 (2 ^ c.dp))
   have q1638 := Oom.fuse_cancel _ _ _ _ _ _ q1636 q1637 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1639 := Oom.fuse_both _ _ _ _ _ _ q1638 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1640 := Oom.fuse_neg _ _ _ _ _ _ q1639 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1635
   have q1641 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1637 (Oom.dot (Int.ofNat 1) (Oom.L c.dp) Oom.dotZ)))) _ q1574 q1640
   have q1642 := Oom.fuse_cancel _ _ _ _ _ _ q1549 q1637 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1643 := Oom.fuse_both _ _ _ _ _ _ q1642 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1644 := Oom.fuse_pos _ _ _ _ _ _ q1643 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1641)
   have q1645 := Oom.fuse_left _ _ _ _ _ _ q1558 q1637 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1646 := Oom.fuse_cancel _ _ _ _ _ _ q1645 q1565 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1647 := Oom.fuse_both _ _ _ _ _ _ q1646 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1648 := Oom.fuse_neg _ _ _ _ _ _ q1647 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1644
   have q1649 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1565 (Oom.dot (Int.ofNat 1) q1637 Oom.dotZ)))) _ q1573 q1648
   have q1650 := Oom.fuse_cancel _ _ _ _ _ _ q1549 q1565 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1651 := Oom.fuse_both _ _ _ _ _ _ q1650 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1652 := Oom.fuse_pos _ _ _ _ _ _ q1651 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1649)
   have q1653 := Oom.fuse_left _ _ _ _ _ _ q1435 q1565 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1654 := Oom.fuse_cancel _ _ _ _ _ _ q1653 (Oom.L (shield 10000)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1655 := Oom.fuse_both _ _ _ _ _ _ q1654 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1656 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 14) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 10000)) Oom.dotZ)) (Oom.Laws.L_num_up _ _ (shield_eq 10000) 14 rfl)
   have q1657 := Oom.fuse_pos _ _ _ _ _ _ q1655 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1652 q1656
   have q1658 := Oom.fuse_neg _ _ _ _ _ _ q1572 rfl rfl rfl false false q1657
   have q1659 := Oom.fuse_both _ _ _ _ _ _ q1602 Oom.dotU (Int.negSucc 14) (Int.negSucc 58) (Int.negSucc 73) rfl
   have q1660 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000) (Int.ofNat 1)
   have q1661 := Oom.fuse_right _ _ _ _ _ _ q1660 q40 (Int.negSucc 999999999999999999) (Int.negSucc 499999999999999999999999999999999999999999999999999999) rfl
   have q1662 := Oom.fuse_cancel _ _ _ _ _ _ q1661 q71 (Int.negSucc 499999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1663 := Oom.fuse_both _ _ _ _ _ _ q1662 Oom.dotU (Int.negSucc 36) (Int.ofNat 0) (Int.negSucc 36) (@Eq.refl ℤ (Int.negSucc 36))
   have q1664 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000000000000000000) (Int.ofNat 500000000000000000000000000000000000000000000000000000000000000000000037)
   have q1665 := Oom.fuse_cancel _ _ _ _ _ _ q1664 q40 (Int.negSucc 499999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1666 := @Eq.refl ℤ (Int.negSucc 500000000000000000000000000000000000000000000000000000000000000000000036)
   have q1667 := Oom.fuse_both _ _ _ _ _ _ q1665 Oom.dotU (Int.negSucc 36) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1666
   have q1668 := Oom.fuse_pos _ _ _ _ _ _ q1667 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q900
   have q1669 := Oom.fuse_pos _ _ _ _ _ _ q1663 rfl rfl rfl true _ q1668 q905
   have q1670 := Oom.fuse_right _ _ _ _ _ _ q837 q71 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 499999999999999999999999999999999999) rfl
   have q1671 := Oom.fuse_cancel _ _ _ _ _ _ q1670 q101 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1672 := Oom.fuse_both _ _ _ _ _ _ q1671 Oom.dotU (Int.negSucc 73) (Int.ofNat 0) (Int.negSucc 36) (@Eq.refl ℤ (Int.negSucc 73))
   have q1673 := Oom.fuse_pos _ _ _ _ _ _ q1672 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1669 q1234
   have q1674 := Oom.fuse_pos _ _ _ _ _ _ q1659 rfl rfl rfl true _ q1673 q1619
   have q1675 := Oom.fuse_cancel _ _ _ _ _ _ q1558 q1564 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1676 := Oom.fuse_both _ _ _ _ _ _ q1675 Oom.dotU (Int.negSucc 0) (Int.ofNat 14) (Int.negSucc 14) rfl
   have q1677 := Oom.fuse_neg _ _ _ _ _ _ q1676 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1674
   have q1678 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1568 q1658 q1677)
   have q1679 := Oom.fuse_cancel _ _ _ _ _ _ q1549 q1564 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1680 := Oom.fuse_both _ _ _ _ _ _ q1679 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) rfl
   have q1681 := Oom.fuse_pos _ _ _ _ _ _ q1680 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1678
   have q1682 := Oom.fuse_left _ _ _ _ _ _ q1558 q1564 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1683 := Oom.fuse_cancel _ _ _ _ _ _ q1682 q1559 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1684 := Oom.fuse_both _ _ _ _ _ _ q1683 Oom.dotU (Int.ofNat 0) (Int.ofNat 14) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
   have q1685 := Oom.fuse_neg _ _ _ _ _ _ q1684 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1681
   have q1686 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1559 (Oom.dot (Int.ofNat 1) q1564 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.pow _ _)) q1685
   have q1687 := Oom.fuse_cancel _ _ _ _ _ _ q1549 q1559 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1688 := Oom.fuse_both _ _ _ _ _ _ q1687 Oom.dotU (Int.negSucc 13) (Int.ofNat 14) (Int.ofNat 0) rfl
   have q1689 := Oom.fuse_pos _ _ _ _ _ _ q1688 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1686)
   have q1690 := Oom.fuse_neg _ _ _ _ _ _ q1562 rfl rfl rfl false false q1689
   have q1691 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1529 (Oom.dot (Int.ofNat 1) q1559 Oom.dotZ)))) _ q1556 q1690
   let q1693 := Oom.L (Nat.clog 2 f.d)
   let q1694 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1693 (Oom.dot (Int.ofNat 1) q1529 Oom.dotZ))
   let q1696 := Oom.dot (Int.negSucc 13) Oom.dotU (Oom.dot (Int.ofNat 1) q1693 q749)
   have q1713 := Oom.fuse_right _ _ _ _ _ _ q1435 q1529 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1714 := Oom.fuse_cancel _ _ _ _ _ _ q1713 q1693 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1715 := Oom.fuse_both _ _ _ _ _ _ q1714 Oom.dotU (Int.negSucc 13) (Int.ofNat 0) (Int.negSucc 13) (@Eq.refl ℤ (Int.negSucc 13))
   have q1719 := fun (q1692 : Oom.Miss false q1694 → False)
     (q1695 : Oom.Miss true q1696 → Oom.Miss true q708 → Oom.Miss true q1419 → Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q1381 → Oom.Miss true q1383 → Oom.Miss true q802 → Oom.Miss true q804 → Oom.Miss true q1384 → Oom.Miss true q989 → Oom.Miss true q750 → False)
     (q1697 : Oom.Miss true (Oom.dot (Int.negSucc 13) Oom.dotU (Oom.dot (Int.ofNat 1) q1529 q749))) (q1698 : Oom.Miss true q708) (q1699 : Oom.Miss true q1419) (q1700 : Oom.Miss true q437) (q1701 : Oom.Miss true q439)
     (q1702 : Oom.Miss true q553) (q1703 : Oom.Miss true q1381) (q1704 : Oom.Miss true q1383) (q1705 : Oom.Miss true q802) (q1706 : Oom.Miss true q804) (q1707 : Oom.Miss true q1384) (q1708 : Oom.Miss true q989)
     (q1709 : Oom.Miss true q750) => have q1711 := (fun (q1710 : Oom.Miss false q1694) => q1692 q1710 :); have q1718 := (fun (q1712 : Oom.Holds false q1694) => have q1716 := (Oom.fuse_pos _ _ _ _ _ _ q1715 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1697 q1712 :); (q1695 q1716 q1698 q1699 q1700 q1701 q1702 q1703 q1704 q1705 q1706 q1707 q1708 q1709 :) :); (Oom.pivot _ _ q1711 q1718 :)
   have q1720 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (@Focus.d_top c f))
   let q1722 := Nat.clog 2 q1172
   let q1723 := Oom.L q1722
   let q1724 := Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q1723 (Oom.dot (Int.ofNat 1) q101 Oom.dotZ))
   let q1726 := Oom.dot (Int.negSucc 13) Oom.dotU (Oom.dot (Int.ofNat 1) q1723 q749)
   have q1743 := Oom.fuse_left _ _ _ _ _ _ q1548 q659 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1744 := Oom.fuse_cancel _ _ _ _ _ _ q1743 q1723 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1745 := Oom.fuse_both _ _ _ _ _ _ q1744 Oom.dotU (Int.negSucc 13) (Int.ofNat 7) (Int.negSucc 6) rfl
   have q1749 := fun (q1721 : Oom.Miss false q1724 → False)
     (q1725 : Oom.Miss true q1696 → Oom.Miss true q1726 → Oom.Miss true q1419 → Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q1381 → Oom.Miss true q1383 → Oom.Miss true q802 → Oom.Miss true q804 → Oom.Miss true q1384 → Oom.Miss true q989 → Oom.Miss true q750 → False)
     (q1727 : Oom.Miss true q1696) (q1728 : Oom.Miss true q708) (q1729 : Oom.Miss true q1419) (q1730 : Oom.Miss true q437) (q1731 : Oom.Miss true q439) (q1732 : Oom.Miss true q553) (q1733 : Oom.Miss true q1381) (q1734 : Oom.Miss true q1383)
     (q1735 : Oom.Miss true q802) (q1736 : Oom.Miss true q804) (q1737 : Oom.Miss true q1384) (q1738 : Oom.Miss true q989) (q1739 : Oom.Miss true q750) => have q1741 := (fun (q1740 : Oom.Miss false q1724) => q1721 q1740 :);
     have q1748 := (fun (q1742 : Oom.Holds false q1724) => have q1746 := (Oom.fuse_pos _ _ _ _ _ _ q1745 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1728 q1742 :);
     (q1725 q1727 q1746 q1729 q1730 q1731 q1732 q1733 q1734 q1735 q1736 q1737 q1738 q1739 :) :); (Oom.pivot _ _ q1741 q1748 :)
   let q1751 := Oom.L (Nat.clog 2 c.s * shield 104)
   have q1754 := fun (q1750 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1751 (Oom.dot (Int.ofNat 1) (Oom.L (shield 104)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 c.s)) Oom.dotZ))))) (q1752 : Oom.Miss false
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1751 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1751 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1750) q1752
   have q1755 := Oom.fuse_left _ _ _ _ _ _ q1557 (Oom.L (Nat.clog 2 c.s)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1756 := Oom.fuse_left _ _ _ _ _ _ q1755 (Oom.L (shield 104)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1757 := Oom.fuse_cancel _ _ _ _ _ _ q1756 q1751 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1758 := Oom.fuse_both _ _ _ _ _ _ q1757 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
   have q1759 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.s_eq c)))
   have q1760 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.S))
   have q1761 := Oom.fuse_left _ _ _ _ _ _ q1557 q1578 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1762 := Oom.fuse_cancel _ _ _ _ _ _ q1761 (Oom.L (Nat.clog 2 (2 ^ c.S)) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1763 := Oom.fuse_both _ _ _ _ _ _ q1762 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1764 := Oom.fuse_neg _ _ _ _ _ _ q1763 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1600
   have q1765 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (2 ^ c.S))) (Oom.dot (Int.ofNat 1) q1578 Oom.dotZ))) :) _ q1760 q1764
   have q1766 := Oom.fuse_cancel _ _ _ _ _ _ q1548 (Oom.L (Nat.clog 2 (2 ^ c.S)) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1767 := Oom.fuse_both _ _ _ _ _ _ q1766 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1768 := Oom.fuse_pos _ _ _ _ _ _ q1767 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1765)
   have q1769 := Oom.fuse_left _ _ _ _ _ _ q1557 (Oom.L (Nat.clog 2 (2 ^ c.S)) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1770 := Oom.fuse_cancel _ _ _ _ _ _ q1769 (Oom.L (Nat.clog 2 c.s)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1771 := Oom.fuse_both _ _ _ _ _ _ q1770 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1772 := Oom.fuse_neg _ _ _ _ _ _ q1771 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1768
   have q1773 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.s)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (2 ^ c.S))) Oom.dotZ))) :) _ q1759 q1772
   have q1774 := Oom.fuse_cancel _ _ _ _ _ _ q1548 (Oom.L (Nat.clog 2 c.s)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1775 := Oom.fuse_both _ _ _ _ _ _ q1774 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1776 := Oom.fuse_pos _ _ _ _ _ _ q1775 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1773)
   have q1777 := Oom.fuse_left _ _ _ _ _ _ q1434 (Oom.L (Nat.clog 2 c.s)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1778 := Oom.fuse_cancel _ _ _ _ _ _ q1777 (Oom.L (shield 104)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1779 := Oom.fuse_both _ _ _ _ _ _ q1778 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1780 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 104)) Oom.dotZ)) (Oom.Laws.L_num_up _ _ (shield_eq 104) 7 rfl)
   have q1781 := Oom.fuse_pos _ _ _ _ _ _ q1779 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1776 q1780
   have q1782 := Oom.fuse_neg _ _ _ _ _ _ q1758 rfl rfl rfl false false q1781
   have q1783 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 8)
   have q1784 := Oom.fuse_right _ _ _ _ _ _ q1783 q71 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 124999999999999999999999999999999999) rfl
   have q1785 := Oom.fuse_cancel _ _ _ _ _ _ q1784 q101 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1786 := Oom.fuse_both _ _ _ _ _ _ q1785 Oom.dotU (Int.negSucc 7) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 7))
   have q1787 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 125000000000000000000000000000000000) (Int.ofNat 1)
   have q1788 := Oom.fuse_right _ _ _ _ _ _ q1787 q40 (Int.negSucc 999999999999999999) (Int.negSucc 124999999999999999999999999999999999999999999999999999) rfl
   have q1789 := Oom.fuse_cancel _ _ _ _ _ _ q1788 q71 (Int.negSucc 124999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1790 := Oom.fuse_both _ _ _ _ _ _ q1789 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1791 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 125000000000000000000000000000000000000000000000000000) (Int.ofNat 125000000000000000000000000000000000000000000000000000000000000000000001)
   have q1792 := Oom.fuse_cancel _ _ _ _ _ _ q1791 q40 (Int.negSucc 124999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1793 := @Eq.refl ℤ (Int.negSucc 125000000000000000000000000000000000000000000000000000000000000000000000)
   have q1794 := Oom.fuse_both _ _ _ _ _ _ q1792 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1793
   have q1795 := Oom.fuse_pos _ _ _ _ _ _ q1794 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q900
   have q1796 := Oom.fuse_pos _ _ _ _ _ _ q1790 rfl rfl rfl true _ q1795 q905
   have q1797 := Oom.fuse_pos _ _ _ _ _ _ q1786 rfl rfl rfl true _ q1796 q1234
   have q1798 := Oom.fuse_cancel _ _ _ _ _ _ q1557 q1751 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1799 := Oom.fuse_both _ _ _ _ _ _ q1798 Oom.dotU (Int.negSucc 0) (Int.ofNat 7) (Int.negSucc 7) rfl
   have q1800 := Oom.fuse_neg _ _ _ _ _ _ q1799 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1797
   have q1801 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1754 q1782 q1800)
   have q1802 := Oom.fuse_cancel _ _ _ _ _ _ q1548 q1751 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1803 := Oom.fuse_both _ _ _ _ _ _ q1802 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
   have q1804 := Oom.fuse_pos _ _ _ _ _ _ q1803 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1801
   have q1805 := Oom.fuse_left _ _ _ _ _ _ q1557 q1751 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1806 := Oom.fuse_cancel _ _ _ _ _ _ q1805 q1723 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1807 := Oom.fuse_both _ _ _ _ _ _ q1806 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
   have q1808 := Oom.fuse_neg _ _ _ _ _ _ q1807 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1804
   have q1809 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1723 (Oom.dot (Int.ofNat 1) q1751 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1722 _ (@Oom.C.pow _ _)) q1808
   let q1811 := Oom.L (Nat.clog 2 f.d + q1722)
   let q1827 := Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q1811 q1530)
   have q1832 := Oom.fuse_both _ _ _ _ _ _ q568 q101 (Int.negSucc 49999) (Int.ofNat 1) (Int.negSucc 49998) rfl
   have q1833 := Oom.fuse_left _ _ _ _ _ _ q1832 q155 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1834 := Oom.fuse_left _ _ _ _ _ _ q1833 q549 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1835 := Oom.fuse_right _ _ _ _ _ _ q1834 q659 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1836 := Oom.fuse_left _ _ _ _ _ _ q1835 q795 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1837 := Oom.fuse_cancel _ _ _ _ _ _ q1836 q1811 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1838 := Oom.fuse_both _ _ _ _ _ _ q1837 Oom.dotU (Int.ofNat 9) (Int.ofNat 15) (Int.ofNat 24) rfl
   have q1843 := fun (q1810 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1811 (Oom.dot (Int.ofNat 1) q1693 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1811 (Oom.dot
     (Int.ofNat 1) q1723 Oom.dotZ))) → False) (q1812 : Oom.Miss true q1419 → Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q1381 → Oom.Miss true q1383 → Oom.Miss true q802 → Oom.Miss true (Oom.dot
     (Int.ofNat 9) Oom.dotU (Oom.dot (Int.ofNat 1) q1811 q799)) → Oom.Miss true q804 → Oom.Miss true q1384 → Oom.Miss true q989 → Oom.Miss true (Oom.dot (Int.negSucc 14) Oom.dotU (Oom.dot
     (Int.ofNat 1) q1811 q749)) → Oom.Miss true q750 → False) (q1813 : Oom.Miss true q1696) (q1814 : Oom.Miss true q1726) (q1815 : Oom.Miss true q1419) (q1816 : Oom.Miss true q437) (q1817 : Oom.Miss true q439) (q1818 : Oom.Miss true q553)
     (q1819 : Oom.Miss true q1381) (q1820 : Oom.Miss true q1383) (q1821 : Oom.Miss true q802) (q1822 : Oom.Miss true q804) (q1823 : Oom.Miss true q1384) (q1824 : Oom.Miss true q989) (q1825 : Oom.Miss true q750) => have q1830 := (fun
     (q1826 : Oom.Miss false q1827) => have q1828 := (Oom.fuse_neg (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1811 (Oom.dot (Int.ofNat 1) q1693 Oom.dotZ))) q1827 q1696
     (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q1530 _ (@Oom.fuse_left _ _ _ _ q1530 q749 q1558 q1693 _ _ (@Eq.refl ℤ (Int.ofNat 1))) q1811 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
     (Int.negSucc 13))) rfl rfl rfl false false q1813 q1826 :); have q1829 := (Oom.fuse_neg (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1811 (Oom.dot
     (Int.ofNat 1) q1723 Oom.dotZ))) q1827 q1726 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q1530 _ (@Oom.fuse_left _ _ _ _ q1530 q749 q1558 q1723 _ _ (@Eq.refl ℤ (Int.ofNat 1))) q1811 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
     (@Eq.refl ℤ (Int.negSucc 13))) rfl rfl rfl false false q1814 q1826 :); (q1810 q1828 q1829 :) :); have q1839 := (Oom.weaken true true (Int.ofNat 24) (Int.ofNat 25) q801 rfl q1821 :); have q1842 := (fun (q1831 : Oom.Holds false q1827) =>
     have q1840 := (Oom.fuse_pos _ _ _ _ _ _ q1838 rfl rfl rfl true _ q1839 q1831 :); (q1812 q1815 q1816 q1817 q1818 q1819 q1820 q1821 q1840 q1822 q1823 q1824 (@Oom.fuse_pos _ _ _ _ q1827 _ (@Oom.fuse_both _ _ _ _ _ _
     (@Oom.fuse_cancel _ _ _ q749 q1530 _ q1549 q1811 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero q1831) q1825 :) :);
     (Oom.pivot _ _ q1830 q1842 :)
   have q1844 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 f.d + q1722))
   let q1846 := Oom.L (Nat.clog 2 f.w)
   let q1847 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1846 (Oom.dot (Int.ofNat 1) q1811 Oom.dotZ))
   let q1849 := Oom.dot (Int.ofNat 1) q1846 q799
   let q1850 := Oom.dot (Int.ofNat 9) Oom.dotU q1849
   let q1851 := Oom.dot (Int.negSucc 14) Oom.dotU (Oom.dot (Int.ofNat 1) q1846 q749)
   have q1868 := Oom.fuse_right _ _ _ _ _ _ q1401 q1811 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1869 := Oom.fuse_cancel _ _ _ _ _ _ q1868 q1846 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1870 := Oom.fuse_both _ _ _ _ _ _ q1869 Oom.dotU (Int.ofNat 9) (Int.ofNat 0) (Int.ofNat 9) (@Eq.refl ℤ (Int.ofNat 9))
   have q1872 := Oom.fuse_right _ _ _ _ _ _ q1435 q1811 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1873 := Oom.fuse_cancel _ _ _ _ _ _ q1872 q1846 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1874 := Oom.fuse_both _ _ _ _ _ _ q1873 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
   have q1878 := fun (q1845 : Oom.Miss false q1847 → False)
     (q1848 : Oom.Miss true q1419 → Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q1381 → Oom.Miss true q1383 → Oom.Miss true q802 → Oom.Miss true q1850 → Oom.Miss true q804 → Oom.Miss true q1384 → Oom.Miss true q989 → Oom.Miss true q1851 → Oom.Miss true q750 → False)
     (q1852 : Oom.Miss true q1419) (q1853 : Oom.Miss true q437) (q1854 : Oom.Miss true q439) (q1855 : Oom.Miss true q553) (q1856 : Oom.Miss true q1381) (q1857 : Oom.Miss true q1383) (q1858 : Oom.Miss true q802) (q1859 : Oom.Miss true
     (Oom.dot (Int.ofNat 9) Oom.dotU (Oom.dot (Int.ofNat 1) q1811 q799))) (q1860 : Oom.Miss true q804) (q1861 : Oom.Miss true q1384) (q1862 : Oom.Miss true q989) (q1863 : Oom.Miss true (Oom.dot (Int.negSucc 14) Oom.dotU (Oom.dot
     (Int.ofNat 1) q1811 q749))) (q1864 : Oom.Miss true q750) => have q1866 := (fun (q1865 : Oom.Miss false q1847) => q1845 q1865 :); have q1877 := (fun (q1867 : Oom.Holds false q1847) => have q1871 := (Oom.fuse_pos _ _ _ _ _ _ q1870
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1859 q1867 :); have q1875 := (Oom.fuse_pos _ _ _ _ _ _ q1874 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1863 q1867 :);
     (q1848 q1852 q1853 q1854 q1855 q1856 q1857 q1858 q1871 q1860 q1861 q1862 q1875 q1864 :) :); (Oom.pivot _ _ q1866 q1877 :)
   have q1879 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (@Focus.w_eq c f))
   have q1880 := Oom.fuse_right _ _ _ _ _ _ q59 q1811 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1881 := Oom.fuse_left _ _ _ _ _ _ q1880 (Oom.L (Nat.clog 2 q1173)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1882 := Oom.fuse_cancel _ _ _ _ _ _ q1881 q1846 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1883 := Oom.fuse_both _ _ _ _ _ _ q1882 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1884 := Oom.fuse_cancel _ _ _ _ _ _ q65 q1811 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1885 := Oom.fuse_cancel _ _ _ _ _ _ q1884 (Oom.L (Nat.clog 2 q1173)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1886 := Oom.fuse_both _ _ _ _ _ _ q1885 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1887 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q1173)) (Oom.dot (Int.ofNat 1) q1811 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ q1172))
   have q1888 := Oom.fuse_pos _ _ _ _ _ _ q1886 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1887
   have q1889 := Oom.fuse_neg _ _ _ _ _ _ q1883 rfl rfl rfl false false q1888
   have q1890 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1846 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q1173)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1879) q1889
   let q1892 := Nat.clog 2 q1149
   let q1893 := Oom.L q1892
   let q1894 := Oom.dot (Int.ofNat 10) Oom.dotU (Oom.dot (Int.negSucc 0) q1893 q1416)
   have q1914 := fun (q1891 : Oom.Miss false q1894 → False)
     (q1895 : Oom.Miss true q1419 → Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q1381 → Oom.Miss true q1383 → Oom.Miss true q802 → Oom.Miss true q1850 → Oom.Miss true q804 → Oom.Miss true q1384 → Oom.Miss true q989 → Oom.Miss true q1851 → Oom.Miss true
     (Oom.dot (Int.negSucc 14) Oom.dotU (Oom.dot (Int.ofNat 1) q1893 q749)) → False) (q1896 : Oom.Miss true q1419) (q1897 : Oom.Miss true q437) (q1898 : Oom.Miss true q439) (q1899 : Oom.Miss true q553) (q1900 : Oom.Miss true q1381)
     (q1901 : Oom.Miss true q1383) (q1902 : Oom.Miss true q802) (q1903 : Oom.Miss true q1850) (q1904 : Oom.Miss true q804) (q1905 : Oom.Miss true q1384) (q1906 : Oom.Miss true q989) (q1907 : Oom.Miss true q1851)
     (q1908 : Oom.Miss true q750) => have q1910 := (fun (q1909 : Oom.Miss false q1894) => q1891 q1909 :); have q1913 := (fun (q1911 : Oom.Holds false q1894) => q1895 q1896 q1897 q1898 q1899 q1900 q1901 q1902 q1903 q1904 q1905 q1906 q1907
     (@Oom.fuse_pos _ _ _ _ q1894 q750 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ q749 q1416 _ q1436 q1893 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q1908 q1911) :); (Oom.pivot _ _ q1910 q1913 :)
   let q1916 := Oom.L (q1460 * shield 1000)
   have q1919 := fun (q1915 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1916 (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000)) q1473)))) (q1917 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1916 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q1460 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1916 _ _ _ (@Oom.Order.step _ _ _ _ _ q1473 rfl) rfl) q1915) q1917
   have q1920 := Oom.fuse_left _ _ _ _ _ _ q65 q746 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1921 := Oom.fuse_left _ _ _ _ _ _ q1920 (Oom.L q1460) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1922 := Oom.fuse_cancel _ _ _ _ _ _ q1921 (Oom.L (shield 1000)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1923 := Oom.fuse_both _ _ _ _ _ _ q1922 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1924 := Oom.fuse_pos _ _ _ _ _ _ q1923 rfl rfl rfl true _ q1468 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1000 (shield_eq 1000) 10 (@Eq.refl Bool true)))
   have q1925 := Oom.fuse_left _ _ _ _ _ _ q1469 (Oom.L (shield 1000)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1926 := Oom.fuse_cancel _ _ _ _ _ _ q1925 q1916 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1927 := Oom.fuse_both _ _ _ _ _ _ q1926 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
   have q1928 := Oom.fuse_neg _ _ _ _ _ _ q1927 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1924
   have q1929 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 129)
   have q1930 := Oom.fuse_cancel _ _ _ _ _ _ q1929 q659 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1931 := Oom.fuse_both _ _ _ _ _ _ q1930 Oom.dotU (Int.negSucc 69) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q1932 := Oom.fuse_pos _ _ _ _ _ _ q1931 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1619
   let q1934 := Oom.L (shield 1000000000000000000 * c.M)
   have q1936 := fun (q1933 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q746 (Oom.dot (Int.negSucc 0) q1934 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q1934 q746 _ _ rfl) q1933)
   have q1937 := Oom.fuse_right _ _ _ _ _ _ q59 q659 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1938 := Oom.fuse_left _ _ _ _ _ _ q1937 q1934 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1939 := Oom.fuse_cancel _ _ _ _ _ _ q1938 q746 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1940 := Oom.fuse_both _ _ _ _ _ _ q1939 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
   have q1945 := fun (q1941 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1934 (Oom.dot (Int.negSucc 0) q659 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))))) (q1942 : Oom.Miss false
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) (q1943 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q707)) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
     (@Oom.Order.ins _ q1934 _ _ _ (@Oom.Order.step _ _ _ q659 _ _ rfl) rfl) q1941) q1942 q1943
   have q1946 := Oom.fuse_cancel _ _ _ _ _ _ q736 q659 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1947 := Oom.fuse_cancel _ _ _ _ _ _ q1946 q1934 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1948 := Oom.fuse_both _ _ _ _ _ _ q1947 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
   have q1949 := Oom.fuse_neg _ _ _ _ _ _ q1948 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q743
   have q1950 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 60)
   have q1951 := Oom.fuse_cancel _ _ _ _ _ _ q1950 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1952 := Oom.fuse_both _ _ _ _ _ _ q1951 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q1953 := Oom.fuse_pos _ _ _ _ _ _ q1952 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q742
   let q1954 := Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) q1934 q707)
   have q1955 := Oom.FM.Forward.constImp (Oom.Miss false q1954) _ q1953
   have q1956 := Oom.fuse_cancel _ _ _ _ _ _ q1950 q659 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1957 := Oom.fuse_both _ _ _ _ _ _ q1956 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q1958 := Oom.fuse_pos _ _ _ _ _ _ q1957 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1619
   have q1959 := Oom.FM.Forward.constImp (Oom.Miss false q1954) _ q1958
   have q1960 := Oom.FM.Forward.lift3 _ _ _ _ q1945 q1949 q1955 q1959
   have q1961 := Oom.fuse_cancel _ _ _ _ _ _ q65 q659 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1962 := Oom.fuse_cancel _ _ _ _ _ _ q1961 q1934 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1963 := Oom.fuse_both _ _ _ _ _ _ q1962 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
   have q1964 := Oom.fuse_pos _ _ _ _ _ _ q1963 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1960)
   have q1965 := Oom.fuse_neg _ _ _ _ _ _ q1940 rfl rfl rfl false false q1964
   have q1966 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1936 q1965)
   have q1967 := Oom.fuse_right _ _ _ _ _ _ q65 q659 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1968 := Oom.fuse_cancel _ _ _ _ _ _ q1967 q746 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1969 := Oom.fuse_both _ _ _ _ _ _ q1968 Oom.dotU (Int.negSucc 10) (Int.negSucc 58) (Int.negSucc 69) rfl
   have q1970 := Oom.fuse_pos _ _ _ _ _ _ q1969 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1932 q1966
   have q1971 := Oom.fuse_cancel _ _ _ _ _ _ q1445 q1916 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1972 := Oom.fuse_both _ _ _ _ _ _ q1971 Oom.dotU (Int.negSucc 0) (Int.ofNat 10) (Int.negSucc 10) rfl
   have q1973 := Oom.fuse_neg _ _ _ _ _ _ q1972 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1970
   have q1974 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1919 q1928 q1973)
   have q1975 := Oom.fuse_cancel _ _ _ _ _ _ q1456 q1916 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1976 := Oom.fuse_both _ _ _ _ _ _ q1975 Oom.dotU (Int.negSucc 9) (Int.ofNat 10) (Int.ofNat 0) rfl
   have q1977 := Oom.fuse_pos _ _ _ _ _ _ q1976 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1974
   have q1978 := Oom.fuse_left _ _ _ _ _ _ q1445 q1916 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1979 := Oom.fuse_cancel _ _ _ _ _ _ q1978 q1893 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1980 := Oom.fuse_both _ _ _ _ _ _ q1979 Oom.dotU (Int.ofNat 0) (Int.ofNat 10) (Int.negSucc 9) (@Eq.refl ℤ (Int.negSucc 9))
   have q1981 := Oom.fuse_neg _ _ _ _ _ _ q1980 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1977
   have q1982 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1893 (Oom.dot (Int.ofNat 1) q1916 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1892 _ (@Oom.C.pow _ _)) q1981
   let q1984 := Oom.L (Nat.clog 2 f.w + q1892)
   let q1985 := Oom.dot (Int.negSucc 15) Oom.dotU (Oom.dot (Int.ofNat 1) q1984 q749)
   have q2004 := Oom.fuse_right _ _ _ _ _ _ q65 q101 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2005 := Oom.fuse_right _ _ _ _ _ _ q2004 q659 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2006 := Oom.fuse_left _ _ _ _ _ _ q2005 q1846 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2007 := Oom.fuse_cancel _ _ _ _ _ _ q2006 q1984 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2008 := Oom.fuse_both _ _ _ _ _ _ q2007 Oom.dotU (Int.ofNat 1) (Int.negSucc 15) (Int.negSucc 14) rfl
   have q2010 := Oom.fuse_left _ _ _ _ _ _ q2005 q1893 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2011 := Oom.fuse_cancel _ _ _ _ _ _ q2010 q1984 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2012 := Oom.fuse_both _ _ _ _ _ _ q2011 Oom.dotU (Int.ofNat 1) (Int.negSucc 15) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
   have q2015 := fun (q1983 : Oom.Miss true q1419 → Oom.Miss true q1985 → Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q1381 → Oom.Miss true q1383 → Oom.Miss true q802 → Oom.Miss true q1850 → Oom.Miss true q804 → Oom.Miss true q1384 → Oom.Miss true q989 → False)
     (q1986 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1984 (Oom.dot (Int.ofNat 1) q1846 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1984 (Oom.dot
     (Int.ofNat 1) q1893 Oom.dotZ))) → False) (q1987 : Oom.Miss true q1419) (q1988 : Oom.Miss true q437) (q1989 : Oom.Miss true q439) (q1990 : Oom.Miss true q553) (q1991 : Oom.Miss true q1381) (q1992 : Oom.Miss true q1383)
     (q1993 : Oom.Miss true q802) (q1994 : Oom.Miss true q1850) (q1995 : Oom.Miss true q804) (q1996 : Oom.Miss true q1384) (q1997 : Oom.Miss true q989) (q1998 : Oom.Miss true q1851) (q1999 : Oom.Miss true (Oom.dot (Int.negSucc 14) Oom.dotU
     (Oom.dot (Int.ofNat 1) q1893 q749))) => have q2002 := (fun (q2000 : Oom.Miss true q1985) => q1983 q1987 q2000 q1988 q1989 q1990 q1991 q1992 q1993 q1994 q1995 q1996 q1997 :); have q2014 := (fun (q2003 : Oom.Holds true q1985) =>
     have q2009 := (Oom.fuse_pos _ _ _ _ _ _ q2008 rfl rfl rfl false _ q1998 q2003 :); have q2013 := (Oom.fuse_pos _ _ _ _ _ _ q2012 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1999 q2003 :);
     (q1986 q2009 q2013 :) :); (Oom.pivot _ _ q2002 q2014 :)
   let q2017 := Oom.L (Nat.clog 2 q1042)
   let q2018 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2017 (Oom.dot (Int.ofNat 1) q1984 Oom.dotZ))
   let q2020 := Oom.dot (Int.negSucc 15) Oom.dotU (Oom.dot (Int.ofNat 1) q2017 q749)
   have q2036 := Oom.fuse_right _ _ _ _ _ _ q1435 q1984 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2037 := Oom.fuse_cancel _ _ _ _ _ _ q2036 q2017 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2038 := Oom.fuse_both _ _ _ _ _ _ q2037 Oom.dotU (Int.negSucc 15) (Int.ofNat 0) (Int.negSucc 15) (@Eq.refl ℤ (Int.negSucc 15))
   have q2042 := fun (q2016 : Oom.Miss false q2018 → False)
     (q2019 : Oom.Miss true q1419 → Oom.Miss true q2020 → Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q1381 → Oom.Miss true q1383 → Oom.Miss true q802 → Oom.Miss true q1850 → Oom.Miss true q804 → Oom.Miss true q1384 → Oom.Miss true q989 → False)
     (q2021 : Oom.Miss true q1419) (q2022 : Oom.Miss true q1985) (q2023 : Oom.Miss true q437) (q2024 : Oom.Miss true q439) (q2025 : Oom.Miss true q553) (q2026 : Oom.Miss true q1381) (q2027 : Oom.Miss true q1383) (q2028 : Oom.Miss true q802)
     (q2029 : Oom.Miss true q1850) (q2030 : Oom.Miss true q804) (q2031 : Oom.Miss true q1384) (q2032 : Oom.Miss true q989) => have q2034 := (fun (q2033 : Oom.Miss false q2018) => q2016 q2033 :); have q2041 := (fun
     (q2035 : Oom.Holds false q2018) => have q2039 := (Oom.fuse_pos _ _ _ _ _ _ q2038 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2022 q2035 :);
     (q2019 q2021 q2039 q2023 q2024 q2025 q2026 q2027 q2028 q2029 q2030 q2031 q2032 :) :); (Oom.pivot _ _ q2034 q2041 :)
   have q2043 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (Nat.card_fin (spool f)))
   have q2044 := Oom.fuse_right _ _ _ _ _ _ q59 q1984 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2045 := Oom.fuse_left _ _ _ _ _ _ q2044 (Oom.L (Nat.clog 2 (spool f))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2046 := Oom.fuse_cancel _ _ _ _ _ _ q2045 q2017 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2047 := Oom.fuse_both _ _ _ _ _ _ q2046 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2048 := Oom.fuse_cancel _ _ _ _ _ _ q65 q1984 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2049 := Oom.fuse_cancel _ _ _ _ _ _ q2048 (Oom.L (Nat.clog 2 q1150)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2050 := Oom.fuse_both _ _ _ _ _ _ q2049 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2051 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q1150)) (Oom.dot (Int.ofNat 1) q1984 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.mul _ q1149))
   have q2052 := Oom.fuse_pos _ _ _ _ _ _ q2050 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2051
   have q2053 := Oom.fuse_left _ _ _ _ _ _ q2044 (Oom.L (Nat.clog 2 q1150)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2054 := Oom.fuse_cancel _ _ _ _ _ _ q2053 (Oom.L (Nat.clog 2 (spool f))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2055 := Oom.fuse_both _ _ _ _ _ _ q2054 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2056 := Oom.fuse_neg _ _ _ _ _ _ q2055 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2052
   have q2057 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (spool f))) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q1150)) Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
     (@Oom.Push.cLog _ q1150 (@Oom.eq_le _ q1150 (@Eq.refl ℕ q1150)))) q2056
   have q2058 := Oom.fuse_cancel _ _ _ _ _ _ q2048 (Oom.L (Nat.clog 2 (spool f))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2059 := Oom.fuse_both _ _ _ _ _ _ q2058 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2060 := Oom.fuse_pos _ _ _ _ _ _ q2059 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2057)
   have q2061 := Oom.fuse_neg _ _ _ _ _ _ q2047 rfl rfl rfl false false q2060
   have q2062 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2017 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (spool f))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2043) q2061
   let q2064 := Oom.L (q1414 + Nat.clog 2 q1042)
   let q2079 := Oom.dot (Int.ofNat 17) Oom.dotU (Oom.dot (Int.negSucc 0) q2064 q1530)
   have q2084 := Oom.fuse_left _ _ _ _ _ _ q1836 q985 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2085 := Oom.fuse_cancel _ _ _ _ _ _ q2084 q2064 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2086 := Oom.fuse_both _ _ _ _ _ _ q2085 Oom.dotU (Int.ofNat 4) (Int.ofNat 17) (Int.ofNat 21) (@Eq.refl ℤ (Int.ofNat 21))
   have q2090 := fun (q2063 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2064 (Oom.dot (Int.ofNat 1) q1415 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2064 (Oom.dot
     (Int.ofNat 1) q2017 Oom.dotZ))) → False) (q2065 : Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q1381 → Oom.Miss true q1383 → Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot
     (Int.ofNat 1) q2064 q799)) → Oom.Miss true q1850 → Oom.Miss true q804 → Oom.Miss true q1384 → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2064 q988)) → False) (q2066 : Oom.Miss true q1419)
     (q2067 : Oom.Miss true q2020) (q2068 : Oom.Miss true q437) (q2069 : Oom.Miss true q439) (q2070 : Oom.Miss true q553) (q2071 : Oom.Miss true q1381) (q2072 : Oom.Miss true q1383) (q2073 : Oom.Miss true q802) (q2074 : Oom.Miss true q1850)
     (q2075 : Oom.Miss true q804) (q2076 : Oom.Miss true q1384) (q2077 : Oom.Miss true q989) => have q2082 := (fun (q2078 : Oom.Miss false q2079) => have q2080 := (Oom.fuse_neg (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2064 (Oom.dot (Int.ofNat 1) q1415 Oom.dotZ))) q2079 q1419 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q1530 _ (@Oom.fuse_left _ _ _ _ q1530 q749 q1558 q1415 _ _ (@Eq.refl ℤ
     (Int.ofNat 1))) q2064 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 15))) rfl rfl rfl false false q2066 q2078 :); have q2081 := (Oom.fuse_neg (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1) (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2064 (Oom.dot (Int.ofNat 1) q2017 Oom.dotZ))) q2079 q2020 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q1530 _ (@Oom.fuse_left _ _ _ _ q1530 q749 q1558 q2017 _ _ (@Eq.refl ℤ
     (Int.ofNat 1))) q2064 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 15))) rfl rfl rfl false false q2067 q2078 :); (q2063 q2080 q2081 :) :); have q2089 := (fun (q2083 : Oom.Holds false q2079) =>
     have q2087 := (Oom.fuse_pos _ _ _ _ _ _ q2086 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2077 q2083 :); (q2065 q2068 q2069 q2070 q2071 q2072 (@Oom.fuse_pos _ _ _ _ q2079 q802 (@Oom.fuse_both _ _ _ _ _ q801
     (@Oom.fuse_cancel _ _ _ q799 q1530 q801 q1836 q2064 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 25))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2073 q2083) q2074 q2075 q2076 q2087 :) :);
     (Oom.pivot _ _ q2082 q2089 :)
   have q2091 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1414 + Nat.clog 2 q1042))
   let q2093 := Oom.L q8
   let q2094 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2093 (Oom.dot (Int.ofNat 1) q2064 Oom.dotZ))
   let q2096 := Oom.dot (Int.ofNat 1) q2093 q799
   let q2097 := Oom.dot (Int.ofNat 8) Oom.dotU q2096
   have q2111 := Oom.fuse_right _ _ _ _ _ _ q1401 q2064 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2112 := Oom.fuse_cancel _ _ _ _ _ _ q2111 q2093 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2113 := Oom.fuse_both _ _ _ _ _ _ q2112 Oom.dotU (Int.ofNat 8) (Int.ofNat 0) (Int.ofNat 8) (@Eq.refl ℤ (Int.ofNat 8))
   have q2115 := Oom.fuse_right _ _ _ _ _ _ q1405 q2064 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2116 := Oom.fuse_cancel _ _ _ _ _ _ q2115 q2093 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2117 := Oom.fuse_both _ _ _ _ _ _ q2116 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2121 := fun (q2092 : Oom.Miss false q2094 → False)
     (q2095 : Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q1381 → Oom.Miss true q1383 → Oom.Miss true q2097 → Oom.Miss true q1850 → Oom.Miss true q804 → Oom.Miss true q1384 → Oom.Miss true (Oom.dot
     (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2093 q988)) → False) (q2098 : Oom.Miss true q437) (q2099 : Oom.Miss true q439) (q2100 : Oom.Miss true q553) (q2101 : Oom.Miss true q1381) (q2102 : Oom.Miss true q1383)
     (q2103 : Oom.Miss true (Oom.dot (Int.ofNat 8) Oom.dotU (Oom.dot (Int.ofNat 1) q2064 q799))) (q2104 : Oom.Miss true q1850) (q2105 : Oom.Miss true q804) (q2106 : Oom.Miss true q1384) (q2107 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU
     (Oom.dot (Int.ofNat 1) q2064 q988))) => have q2109 := (fun (q2108 : Oom.Miss false q2094) => q2092 q2108 :); have q2120 := (fun (q2110 : Oom.Holds false q2094) => have q2114 := (Oom.fuse_pos _ _ _ _ _ _ q2113 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2103 q2110 :); have q2118 := (Oom.fuse_pos _ _ _ _ _ _ q2117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2107 q2110 :);
     (q2095 q2098 q2099 q2100 q2101 q2102 q2114 q2104 q2105 q2106 q2118 :) :); (Oom.pivot _ _ q2109 q2120 :)
   have q2122 := Nat.card_prod (Fin q5 × g.F.Site) (Fin (spool f))
   have q2123 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ q2122))
   have q2124 := Oom.fuse_right _ _ _ _ _ _ q59 q2064 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2125 := Oom.fuse_left _ _ _ _ _ _ q2124 (Oom.L (Nat.clog 2 q1043)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2126 := Oom.fuse_cancel _ _ _ _ _ _ q2125 q2093 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2127 := Oom.fuse_both _ _ _ _ _ _ q2126 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2128 := Oom.fuse_cancel _ _ _ _ _ _ q65 q2064 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2129 := Oom.fuse_cancel _ _ _ _ _ _ q2128 (Oom.L (Nat.clog 2 q1043)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2130 := Oom.fuse_both _ _ _ _ _ _ q2129 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2131 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q1043)) (Oom.dot (Int.ofNat 1) q2064 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.mul q1041 q1042))
   have q2132 := Oom.fuse_pos _ _ _ _ _ _ q2130 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2131
   have q2133 := Oom.fuse_neg _ _ _ _ _ _ q2127 rfl rfl rfl false false q2132
   have q2134 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2093 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q1043)) Oom.dotZ)))) _ q2123 q2133
   let q2136 := Oom.L q9
   let q2137 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2136 q988)
   have q2153 := Oom.fuse_right _ _ _ _ _ _ q65 (Oom.V q24) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2154 := Oom.fuse_right _ _ _ _ _ _ q2153 q101 (Int.negSucc 49999) (Int.negSucc 49999) rfl
   have q2155 := Oom.fuse_right _ _ _ _ _ _ q2154 q155 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q2156 := Oom.fuse_right _ _ _ _ _ _ q2155 q549 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2157 := Oom.fuse_right _ _ _ _ _ _ q2156 q795 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2158 := Oom.fuse_right _ _ _ _ _ _ q2157 q985 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2159 := Oom.fuse_left _ _ _ _ _ _ q2158 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2160 := Oom.fuse_cancel _ _ _ _ _ _ q2159 q2136 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2161 := Oom.fuse_both _ _ _ _ _ _ q2160 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) rfl
   have q2163 := Oom.fuse_left _ _ _ _ _ _ q2158 q2093 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2164 := Oom.fuse_cancel _ _ _ _ _ _ q2163 q2136 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2165 := Oom.fuse_both _ _ _ _ _ _ q2164 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2168 := fun (q2135 : Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q1381 → Oom.Miss true q1383 → Oom.Miss true q2097 → Oom.Miss true q1850 → Oom.Miss true q804 → Oom.Miss true q2137 → False)
     (q2138 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2136 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2136 (Oom.dot
     (Int.ofNat 1) q2093 Oom.dotZ))) → False) (q2139 : Oom.Miss true q437) (q2140 : Oom.Miss true q439) (q2141 : Oom.Miss true q553) (q2142 : Oom.Miss true q1381) (q2143 : Oom.Miss true q1383) (q2144 : Oom.Miss true q2097)
     (q2145 : Oom.Miss true q1850) (q2146 : Oom.Miss true q804) (q2147 : Oom.Miss true q1384) (q2148 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2093 q988))) => have q2151 := (fun (q2149 : Oom.Miss true q2137) =>
     q2135 q2139 q2140 q2141 q2142 q2143 q2144 q2145 q2146 q2149 :); have q2167 := (fun (q2152 : Oom.Holds true q2137) => have q2162 := (Oom.fuse_pos _ _ _ _ _ _ q2161 rfl rfl rfl false _ q2147 q2152 :);
     have q2166 := (Oom.fuse_pos _ _ _ _ _ _ q2165 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2148 q2152 :); (q2138 q2162 q2166 :) :); (Oom.pivot _ _ q2151 q2167 :)
   let q2170 := Oom.L q10
   let q2171 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2170 q799)
   have q2186 := Oom.fuse_left _ _ _ _ _ _ q2157 q985 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2187 := Oom.fuse_left _ _ _ _ _ _ q2186 q2136 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2188 := Oom.fuse_cancel _ _ _ _ _ _ q2187 q2170 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2189 := Oom.fuse_both _ _ _ _ _ _ q2188 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q2192 := Oom.fuse_cancel _ _ _ _ _ _ q2157 q2170 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2193 := Oom.fuse_both _ _ _ _ _ _ q2192 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) rfl
   have q2196 := fun (q2169 : Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q2171 → Oom.Miss true q1381 → Oom.Miss true q1383 → Oom.Miss true q2097 → Oom.Miss true q1850 → Oom.Miss true q804 → False)
     (q2172 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2170 (Oom.dot (Int.ofNat 1) q2136 (Oom.dot (Int.ofNat 1) q985 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2170 Oom.dotZ)) → False) (q2173 : Oom.Miss true q437) (q2174 : Oom.Miss true q439) (q2175 : Oom.Miss true q553) (q2176 : Oom.Miss true q1381) (q2177 : Oom.Miss true q1383) (q2178 : Oom.Miss true q2097)
     (q2179 : Oom.Miss true q1850) (q2180 : Oom.Miss true q804) (q2181 : Oom.Miss true q2137) => have q2184 := (fun (q2182 : Oom.Miss true q2171) => q2169 q2173 q2174 q2175 q2182 q2176 q2177 q2178 q2179 q2180 :);
     have q2191 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 7) q799 rfl q2176 :); have q2195 := (fun (q2185 : Oom.Holds true q2171) => have q2190 := (Oom.fuse_pos _ _ _ _ _ _ q2189 rfl rfl rfl false _ q2181 q2185 :);
     have q2194 := (Oom.fuse_pos _ _ _ _ _ _ q2193 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2191 q2185 :); (q2172 q2190 q2194 :) :); (Oom.pivot _ _ q2184 q2195 :)
   let q2198 := Oom.L q12
   let q2199 := Oom.dot (Int.ofNat 1) q2170 Oom.dotZ
   let q2200 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2198 q2199)
   let q2202 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2198 q799)
   have q2215 := Oom.fuse_right _ _ _ _ _ _ q1401 q2170 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2216 := Oom.fuse_cancel _ _ _ _ _ _ q2215 q2198 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2217 := Oom.fuse_both _ _ _ _ _ _ q2216 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q2221 := fun (q2197 : Oom.Miss false q2200 → False)
     (q2201 : Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q2202 → Oom.Miss true q1381 → Oom.Miss true q1383 → Oom.Miss true q2097 → Oom.Miss true q1850 → Oom.Miss true q804 → False)
     (q2203 : Oom.Miss true q437) (q2204 : Oom.Miss true q439) (q2205 : Oom.Miss true q553) (q2206 : Oom.Miss true q2171) (q2207 : Oom.Miss true q1381) (q2208 : Oom.Miss true q1383) (q2209 : Oom.Miss true q2097)
     (q2210 : Oom.Miss true q1850) (q2211 : Oom.Miss true q804) => have q2213 := (fun (q2212 : Oom.Miss false q2200) => q2197 q2212 :); have q2220 := (fun (q2214 : Oom.Holds false q2200) => have q2218 := (Oom.fuse_pos _ _ _ _ _ _ q2217
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2206 q2214 :); (q2201 q2203 q2204 q2205 q2218 q2207 q2208 q2209 q2210 q2211 :) :); (Oom.pivot _ _ q2213 q2220 :)
   have q2222 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q12))
   have q2223 := Oom.fuse_right _ _ _ _ _ _ q59 q2170 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q2224 := Oom.L q11
   have q2225 := Oom.fuse_left _ _ _ _ _ _ q2223 q2224 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2226 := Oom.fuse_cancel _ _ _ _ _ _ q2225 q2198 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2227 := Oom.fuse_both _ _ _ _ _ _ q2226 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2228 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q11))
   let q2229 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2224 q2199)
   have q2230 := Oom.fuse_cancel _ _ _ _ _ _ q65 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2231 := Oom.fuse_both _ _ _ _ _ _ q2230 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2232 := Oom.fuse_pos _ _ _ _ _ _ q2231 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q2233 := Oom.FM.Forward.constImp (Oom.Miss false q2229) _ q2232
   have q2234 := Oom.FM.Forward.lift2 (Oom.Miss false q2229) _ _ (And.right q2228) (@Oom.FM.Forward.trivialImp _) q2233
   have q2235 := Oom.fuse_cancel _ _ _ _ _ _ q65 q2170 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2236 := Oom.fuse_cancel _ _ _ _ _ _ q2235 q2224 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2237 := Oom.fuse_both _ _ _ _ _ _ q2236 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2238 := Oom.fuse_pos _ _ _ _ _ _ q2237 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2234)
   have q2239 := Oom.fuse_neg _ _ _ _ _ _ q2227 rfl rfl rfl false false q2238
   have q2240 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2198 (Oom.dot (Int.ofNat 1) q2224 Oom.dotZ)))) _ _ (And.right q2222) q2239 (@Oom.FM.Forward.constImp _ _ q2232)
   let q2243 := Oom.dot (Int.ofNat 2) Oom.dotU q799
   let q2244 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q1382)
   let q2245 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q2096)
   let q2246 := Oom.dot (Int.ofNat 1) (Oom.L 16) q799
   let q2247 := Oom.dot (Int.ofNat 3) Oom.dotU q2246
   let q2248 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q1849)
   have q2262 := Oom.fuse_left _ _ _ _ _ _ q1401 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2263 := Oom.fuse_cancel _ _ _ _ _ _ q2262 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2264 := Oom.fuse_both _ _ _ _ _ _ q2263 Oom.dotU (Int.ofNat 4) (Int.ofNat 4) (Int.ofNat 8) rfl
   have q2266 := Oom.fuse_left _ _ _ _ _ _ q1401 q2093 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2267 := Oom.fuse_cancel _ _ _ _ _ _ q2266 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2268 := Oom.fuse_both _ _ _ _ _ _ q2267 Oom.dotU (Int.ofNat 4) (Int.ofNat 4) (Int.ofNat 8) rfl
   have q2270 := Oom.fuse_left _ _ _ _ _ _ q1401 q1846 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2271 := Oom.fuse_cancel _ _ _ _ _ _ q2270 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2272 := Oom.fuse_both _ _ _ _ _ _ q2271 Oom.dotU (Int.ofNat 5) (Int.ofNat 4) (Int.ofNat 9) rfl
   have q2274 := Oom.fuse_left _ _ _ _ _ _ q1400 q746 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2275 := Oom.fuse_left _ _ _ _ _ _ q2274 q795 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2276 := Oom.fuse_cancel _ _ _ _ _ _ q2275 (Oom.L 16) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2277 := Oom.fuse_both _ _ _ _ _ _ q2276 Oom.dotU (Int.ofNat 20) (Int.ofNat 4) (Int.ofNat 24) rfl
   have q2281 := fun (q2241 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 16) Oom.dotZ)) → False)
     (q2242 : Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q2202 → Oom.Miss true q2243 → Oom.Miss true q2244 → Oom.Miss true q2245 → Oom.Miss true q2247 → Oom.Miss true q2248 → Oom.Miss true (Oom.dot
     (Int.ofNat 20) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q803)) → False) (q2249 : Oom.Miss true q437) (q2250 : Oom.Miss true q439) (q2251 : Oom.Miss true q553) (q2252 : Oom.Miss true q2202) (q2253 : Oom.Miss true q1381)
     (q2254 : Oom.Miss true q1383) (q2255 : Oom.Miss true q2097) (q2256 : Oom.Miss true q1850) (q2257 : Oom.Miss true q804) => have q2259 := (fun (q2258 : Oom.Miss false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 16) Oom.dotZ))) => q2241 q2258 :); have q2261 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 7) q799 rfl q2253 :); have q2280 := (fun (q2260 : Oom.Holds false (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0)
     (Oom.L 16) Oom.dotZ))) => have q2265 := (Oom.fuse_pos _ _ _ _ _ _ q2264 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2254 q2260 :); have q2269 := (Oom.fuse_pos _ _ _ _ _ _ q2268 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2255 q2260 :); have q2273 := (Oom.fuse_pos _ _ _ _ _ _ q2272 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2256 q2260 :);
     have q2278 := (Oom.fuse_pos _ _ _ _ _ _ q2277 rfl rfl rfl true _ q2257 q2260 :); (q2242 q2249 q2250 q2251 q2252 q2261 q2265 q2269 (@Oom.fuse_pos _ _ _ q2247 _ q1381 (@Oom.fuse_both _ _ _ q2246 _ q799
     (@Oom.fuse_cancel _ _ _ q799 _ q799 q1401 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2253 q2260) q2273 q2278 :) :); (Oom.pivot _ _ q2259 q2280 :)
   have q2282 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 16) 4 (@Eq.refl Bool true)
   let q2284 := Oom.L (Nat.clog 2 q3)
   let q2285 := Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q2284 q1416)
   have q2300 := Oom.fuse_right _ _ _ _ _ _ q1400 q746 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2301 := Oom.fuse_left _ _ _ _ _ _ q2300 q795 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2302 := Oom.fuse_left _ _ _ _ _ _ q2301 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2303 := Oom.fuse_cancel _ _ _ _ _ _ q2302 q2284 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2304 := Oom.fuse_both _ _ _ _ _ _ q2303 Oom.dotU (Int.ofNat 5) (Int.ofNat 15) (Int.ofNat 20) rfl
   have q2308 := fun (q2283 : Oom.Miss false q2285 → False)
     (q2286 : Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q2202 → Oom.Miss true q2243 → Oom.Miss true q2244 → Oom.Miss true q2245 → Oom.Miss true q2247 → Oom.Miss true q2248 → Oom.Miss true (Oom.dot
     (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q2284 q2246)) → False) (q2287 : Oom.Miss true q437) (q2288 : Oom.Miss true q439) (q2289 : Oom.Miss true q553) (q2290 : Oom.Miss true q2202) (q2291 : Oom.Miss true q2243)
     (q2292 : Oom.Miss true q2244) (q2293 : Oom.Miss true q2245) (q2294 : Oom.Miss true q2247) (q2295 : Oom.Miss true q2248) (q2296 : Oom.Miss true (Oom.dot (Int.ofNat 20) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 16) q803))) =>
     have q2298 := (fun (q2297 : Oom.Miss false q2285) => q2283 q2297 :); have q2307 := (fun (q2299 : Oom.Holds false q2285) => have q2305 := (Oom.fuse_pos _ _ _ _ _ _ q2304 rfl rfl rfl true _ q2296 q2299 :);
     (q2286 q2287 q2288 q2289 q2290 q2291 q2292 q2293 q2294 q2295 q2305 :) :); (Oom.pivot _ _ q2298 q2307 :)
   let q2310 := Oom.L (q1460 * shield 20000)
   have q2313 := fun (q2309 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2310 (Oom.dot (Int.ofNat 1) (Oom.L (shield 20000)) q1473)))) (q2311 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2310 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q1460 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2310 _ _ _ (@Oom.Order.step _ _ _ _ _ q1473 rfl) rfl) q2309) q2311
   have q2314 := Oom.fuse_left _ _ _ _ _ _ q1469 (Oom.L (shield 20000)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2315 := Oom.fuse_cancel _ _ _ _ _ _ q2314 q2310 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2316 := Oom.fuse_both _ _ _ _ _ _ q2315 Oom.dotU (Int.ofNat 0) (Int.ofNat 15) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
   have q2317 := Oom.fuse_cancel _ _ _ _ _ _ q1921 (Oom.L (shield 20000)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2318 := Oom.fuse_both _ _ _ _ _ _ q2317 Oom.dotU (Int.negSucc 14) (Int.ofNat 15) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2319 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 20000)) Oom.dotZ)) (Oom.Laws.L_num_up _ _ (shield_eq 20000) 15 rfl)
   have q2320 := Oom.fuse_pos _ _ _ _ _ _ q2318 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1468 q2319
   have q2321 := Oom.fuse_neg _ _ _ _ _ _ q2316 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2320
   have q2322 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 134)
   have q2323 := Oom.fuse_cancel _ _ _ _ _ _ q2322 q659 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2324 := Oom.fuse_both _ _ _ _ _ _ q2323 Oom.dotU (Int.negSucc 74) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q2325 := Oom.fuse_pos _ _ _ _ _ _ q2324 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1619
   have q2326 := Oom.fuse_both _ _ _ _ _ _ q1968 Oom.dotU (Int.negSucc 15) (Int.negSucc 58) (Int.negSucc 74) rfl
   have q2327 := Oom.fuse_pos _ _ _ _ _ _ q2326 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2325 q1966
   have q2328 := Oom.fuse_cancel _ _ _ _ _ _ q1445 q2310 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2329 := Oom.fuse_both _ _ _ _ _ _ q2328 Oom.dotU (Int.negSucc 0) (Int.ofNat 15) (Int.negSucc 15) rfl
   have q2330 := Oom.fuse_neg _ _ _ _ _ _ q2329 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2327
   have q2331 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2313 q2321 q2330)
   have q2332 := Oom.fuse_cancel _ _ _ _ _ _ q1456 q2310 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2333 := Oom.fuse_both _ _ _ _ _ _ q2332 Oom.dotU (Int.negSucc 14) (Int.ofNat 15) (Int.ofNat 0) rfl
   have q2334 := Oom.fuse_pos _ _ _ _ _ _ q2333 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2331
   have q2335 := Oom.fuse_left _ _ _ _ _ _ q1445 q2310 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q2336 := Oom.L (Nat.clog 2 (c.r0 ^ shield 20000))
   have q2337 := Oom.fuse_cancel _ _ _ _ _ _ q2335 q2336 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2338 := Oom.fuse_both _ _ _ _ _ _ q2337 Oom.dotU (Int.ofNat 0) (Int.ofNat 15) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
   have q2339 := Oom.fuse_neg _ _ _ _ _ _ q2338 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2334
   have q2340 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2336 (Oom.dot (Int.ofNat 1) q2310 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.pow _ _)) q2339
   have q2341 := Oom.fuse_cancel _ _ _ _ _ _ q1456 q2336 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2342 := Oom.fuse_both _ _ _ _ _ _ q2341 Oom.dotU (Int.negSucc 14) (Int.ofNat 15) (Int.ofNat 0) rfl
   have q2343 := Oom.fuse_pos _ _ _ _ _ _ q2342 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2340)
   have q2344 := Oom.fuse_left _ _ _ _ _ _ q1445 q2336 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2345 := Oom.fuse_cancel _ _ _ _ _ _ q2344 q2284 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2346 := Oom.fuse_both _ _ _ _ _ _ q2345 Oom.dotU (Int.ofNat 0) (Int.ofNat 15) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
   have q2347 := Oom.fuse_neg _ _ _ _ _ _ q2346 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2343
   have q2348 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2284 (Oom.dot (Int.ofNat 1) q2336 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.Push.cLog q3 _ q878)) q2347
   let q2350 := Oom.L (Nat.clog 2 f.w + Nat.clog 2 q3)
   let q2351 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q2350 q2246)
   have q2367 := Oom.fuse_left _ _ _ _ _ _ q2157 q1846 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2368 := Oom.fuse_right _ _ _ _ _ _ q2367 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2369 := Oom.fuse_cancel _ _ _ _ _ _ q2368 q2350 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2370 := Oom.fuse_both _ _ _ _ _ _ q2369 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q2372 := Oom.fuse_right _ _ _ _ _ _ q2157 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2373 := Oom.fuse_left _ _ _ _ _ _ q2372 q2284 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2374 := Oom.fuse_cancel _ _ _ _ _ _ q2373 q2350 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2375 := Oom.fuse_both _ _ _ _ _ _ q2374 Oom.dotU (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 5) (@Eq.refl ℤ (Int.ofNat 5))
   have q2378 := fun (q2349 : Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q2202 → Oom.Miss true q2243 → Oom.Miss true q2244 → Oom.Miss true q2245 → Oom.Miss true q2247 → Oom.Miss true q2351 → False)
     (q2352 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2350 (Oom.dot (Int.ofNat 1) q1846 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2350 (Oom.dot
     (Int.ofNat 1) q2284 Oom.dotZ))) → False) (q2353 : Oom.Miss true q437) (q2354 : Oom.Miss true q439) (q2355 : Oom.Miss true q553) (q2356 : Oom.Miss true q2202) (q2357 : Oom.Miss true q2243) (q2358 : Oom.Miss true q2244)
     (q2359 : Oom.Miss true q2245) (q2360 : Oom.Miss true q2247) (q2361 : Oom.Miss true q2248) (q2362 : Oom.Miss true (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.ofNat 1) q2284 q2246))) => have q2365 := (fun
     (q2363 : Oom.Miss true q2351) => q2349 q2353 q2354 q2355 q2356 q2357 q2358 q2359 q2360 q2363 :); have q2377 := (fun (q2366 : Oom.Holds true q2351) => have q2371 := (Oom.fuse_pos _ _ _ _ _ _ q2370 rfl rfl rfl false _ q2361 q2366 :);
     have q2376 := (Oom.fuse_pos _ _ _ _ _ _ q2375 rfl rfl rfl false _ q2362 q2366 :); (q2352 q2371 q2376 :) :); (Oom.pivot _ _ q2365 q2377 :)
   let q2380 := Nat.clog 2 (f.w * q3)
   let q2381 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2380) (Oom.dot (Int.ofNat 1) q2350 Oom.dotZ))
   let q2383 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2380) q2246)
   have q2396 := Oom.fuse_left _ _ _ _ _ _ q1401 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2397 := Oom.fuse_right _ _ _ _ _ _ q2396 q2350 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2398 := Oom.fuse_cancel _ _ _ _ _ _ q2397 (Oom.L q2380) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2399 := Oom.fuse_both _ _ _ _ _ _ q2398 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2403 := fun (q2379 : Oom.Miss false q2381 → False)
     (q2382 : Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q2202 → Oom.Miss true q2243 → Oom.Miss true q2244 → Oom.Miss true q2245 → Oom.Miss true q2247 → Oom.Miss true q2383 → False)
     (q2384 : Oom.Miss true q437) (q2385 : Oom.Miss true q439) (q2386 : Oom.Miss true q553) (q2387 : Oom.Miss true q2202) (q2388 : Oom.Miss true q2243) (q2389 : Oom.Miss true q2244) (q2390 : Oom.Miss true q2245)
     (q2391 : Oom.Miss true q2247) (q2392 : Oom.Miss true q2351) => have q2394 := (fun (q2393 : Oom.Miss false q2381) => q2379 q2393 :); have q2402 := (fun (q2395 : Oom.Holds false q2381) =>
     have q2400 := (Oom.fuse_pos _ _ _ _ _ _ q2399 rfl rfl rfl true _ q2392 q2395 :); (q2382 q2384 q2385 q2386 q2387 q2388 q2389 q2390 q2391 q2400 :) :); (Oom.pivot _ _ q2394 q2402 :)
   let q2406 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) q2246)
   have q2421 := fun (q2404 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ)) → False)
     (q2405 : Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q2202 → Oom.Miss true q2243 → Oom.Miss true q2244 → Oom.Miss true q2245 → Oom.Miss true q2406 → Oom.Miss true q2383 → False)
     (q2407 : Oom.Miss true q437) (q2408 : Oom.Miss true q439) (q2409 : Oom.Miss true q553) (q2410 : Oom.Miss true q2202) (q2411 : Oom.Miss true q2243) (q2412 : Oom.Miss true q2244) (q2413 : Oom.Miss true q2245)
     (q2414 : Oom.Miss true q2247) (q2415 : Oom.Miss true q2383) => have q2417 := (fun (q2416 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) => q2404 q2416 :);
     have q2420 := (fun (q2418 : Oom.Holds false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) => q2405 q2407 q2408 q2409 q2410 q2411 q2412 q2413 (@Oom.fuse_pos _ _ _ q2406 _ q2247
     (@Oom.fuse_both _ _ _ _ _ q2246 (@Oom.fuse_cancel _ _ _ q2246 _ q2246 q2396 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2414 q2418) q2415 :);
     (Oom.pivot _ _ q2417 q2420 :)
   have q2422 := Oom.C.num _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true) (@Eq.refl Bool true)
   have q2423 := Oom.fuse_left _ _ _ _ _ _ q59 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2424 := Oom.fuse_cancel _ _ _ _ _ _ q2423 (Oom.L (Nat.clog 2 1)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2425 := Oom.fuse_both _ _ _ _ _ _ q2424 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2426 := Oom.fuse_both _ _ _ _ _ _ q2230 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q2427 := Oom.fuse_pos _ _ _ _ _ _ q2426 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q2428 := Oom.fuse_neg _ _ _ _ _ _ q2425 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2427
   have q2429 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 1)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q2422)) q2428
   let q2431 := max q2380 (Nat.clog 2 1)
   let q2432 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2431) q2246)
   have q2447 := Oom.fuse_left _ _ _ _ _ _ q2372 (Oom.L q2380) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2448 := Oom.fuse_cancel _ _ _ _ _ _ q2447 (Oom.L q2431) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2449 := Oom.fuse_both _ _ _ _ _ _ q2448 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2451 := Oom.fuse_left _ _ _ _ _ _ q2372 (Oom.L (Nat.clog 2 1)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2452 := Oom.fuse_cancel _ _ _ _ _ _ q2451 (Oom.L q2431) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2453 := Oom.fuse_both _ _ _ _ _ _ q2452 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2456 := fun (q2430 : Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q2202 → Oom.Miss true q2243 → Oom.Miss true q2244 → Oom.Miss true q2245 → Oom.Miss true q2406 → Oom.Miss true q2432 → False)
     (q2433 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2431) (Oom.dot (Int.ofNat 1) (Oom.L q2380) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2431)
     (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 1)) Oom.dotZ))) → False) (q2434 : Oom.Miss true q437) (q2435 : Oom.Miss true q439) (q2436 : Oom.Miss true q553) (q2437 : Oom.Miss true q2202) (q2438 : Oom.Miss true q2243)
     (q2439 : Oom.Miss true q2244) (q2440 : Oom.Miss true q2245) (q2441 : Oom.Miss true q2406) (q2442 : Oom.Miss true q2383) => have q2445 := (fun (q2443 : Oom.Miss true q2432) =>
     q2430 q2434 q2435 q2436 q2437 q2438 q2439 q2440 q2441 q2443 :); have q2455 := (fun (q2446 : Oom.Holds true q2432) => have q2450 := (Oom.fuse_pos _ _ _ _ _ _ q2449 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q2442 q2446 :); have q2454 := (Oom.fuse_pos _ _ _ _ _ _ q2453 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2441 q2446 :); (q2433 q2450 q2454 :) :); (Oom.pivot _ _ q2445 q2455 :)
   let q2458 := Oom.L (q2431 + 1)
   let q2459 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2458 q2246)
   have q2474 := Oom.fuse_left _ _ _ _ _ _ q2372 (Oom.L q2431) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2475 := Oom.fuse_cancel _ _ _ _ _ _ q2474 q2458 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2476 := Oom.fuse_both _ _ _ _ _ _ q2475 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2478 := Oom.fuse_left _ _ _ _ _ _ q2157 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2479 := Oom.fuse_right _ _ _ _ _ _ q2478 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2480 := Oom.fuse_cancel _ _ _ _ _ _ q2479 q2458 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2481 := Oom.fuse_both _ _ _ _ _ _ q2480 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2484 := fun (q2457 : Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q2202 → Oom.Miss true q2243 → Oom.Miss true q2459 → Oom.Miss true q2244 → Oom.Miss true q2245 → Oom.Miss true q2406 → False)
     (q2460 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2458 (Oom.dot (Int.ofNat 1) (Oom.L q2431) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2458 (Oom.dot
     (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q2461 : Oom.Miss true q437) (q2462 : Oom.Miss true q439) (q2463 : Oom.Miss true q553) (q2464 : Oom.Miss true q2202) (q2465 : Oom.Miss true q2243) (q2466 : Oom.Miss true q2244)
     (q2467 : Oom.Miss true q2245) (q2468 : Oom.Miss true q2406) (q2469 : Oom.Miss true q2432) => have q2472 := (fun (q2470 : Oom.Miss true q2459) => q2457 q2461 q2462 q2463 q2464 q2465 q2470 q2466 q2467 q2468 :); have q2483 := (fun
     (q2473 : Oom.Holds true q2459) => have q2477 := (Oom.fuse_pos _ _ _ _ _ _ q2476 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2469 q2473 :);
     have q2482 := (Oom.fuse_pos _ _ _ _ _ _ q2481 rfl rfl rfl false _ q2466 q2473 :); (q2460 q2477 q2482 :) :); (Oom.pivot _ _ q2472 q2483 :)
   let q2486 := Nat.clog 2 (f.w * q3 + 1)
   let q2487 := Oom.L q2486
   let q2488 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2487 (Oom.dot (Int.ofNat 1) q2458 Oom.dotZ))
   let q2490 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2487 q2246)
   have q2503 := Oom.fuse_right _ _ _ _ _ _ q2396 q2458 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2504 := Oom.fuse_cancel _ _ _ _ _ _ q2503 q2487 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2505 := Oom.fuse_both _ _ _ _ _ _ q2504 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q2509 := fun (q2485 : Oom.Miss false q2488 → False)
     (q2489 : Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q2202 → Oom.Miss true q2243 → Oom.Miss true q2490 → Oom.Miss true q2244 → Oom.Miss true q2245 → Oom.Miss true q2406 → False)
     (q2491 : Oom.Miss true q437) (q2492 : Oom.Miss true q439) (q2493 : Oom.Miss true q553) (q2494 : Oom.Miss true q2202) (q2495 : Oom.Miss true q2243) (q2496 : Oom.Miss true q2459) (q2497 : Oom.Miss true q2244)
     (q2498 : Oom.Miss true q2245) (q2499 : Oom.Miss true q2406) => have q2501 := (fun (q2500 : Oom.Miss false q2488) => q2485 q2500 :); have q2508 := (fun (q2502 : Oom.Holds false q2488) => have q2506 := (Oom.fuse_pos _ _ _ _ _ _ q2505
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2496 q2502 :); (q2489 q2491 q2492 q2493 q2494 q2495 q2506 q2497 q2498 q2499 :) :); (Oom.pivot _ _ q2501 q2508 :)
   let q2511 := max q8 (Nat.clog 2 1)
   let q2512 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q2511) q2246)
   have q2527 := Oom.fuse_left _ _ _ _ _ _ q2157 q2093 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2528 := Oom.fuse_right _ _ _ _ _ _ q2527 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2529 := Oom.fuse_cancel _ _ _ _ _ _ q2528 (Oom.L q2511) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2530 := Oom.fuse_both _ _ _ _ _ _ q2529 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2534 := fun (q2510 : Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q2202 → Oom.Miss true q2243 → Oom.Miss true q2490 → Oom.Miss true q2512 → Oom.Miss true q2244 → False) (q2513 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2511) (Oom.dot (Int.ofNat 1) q2093 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q2511) (Oom.dot (Int.ofNat 1) (Oom.L
     (Nat.clog 2 1)) Oom.dotZ))) → False) (q2514 : Oom.Miss true q437) (q2515 : Oom.Miss true q439) (q2516 : Oom.Miss true q553) (q2517 : Oom.Miss true q2202) (q2518 : Oom.Miss true q2243) (q2519 : Oom.Miss true q2490)
     (q2520 : Oom.Miss true q2244) (q2521 : Oom.Miss true q2245) (q2522 : Oom.Miss true q2406) => have q2525 := (fun (q2523 : Oom.Miss true q2512) => q2510 q2514 q2515 q2516 q2517 q2518 q2519 q2523 q2520 :); have q2533 := (fun
     (q2526 : Oom.Holds true q2512) => have q2531 := (Oom.fuse_pos _ _ _ _ _ _ q2530 rfl rfl rfl false _ q2521 q2526 :); (q2513 q2531 (@Oom.fuse_pos _ _ _ _ q2512 q2406 (@Oom.fuse_both _ _ _ _ _ _
     (@Oom.fuse_cancel _ _ _ _ q2246 _ q2451 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2522 q2526) :) :); (Oom.pivot _ _ q2525 q2533 :)
   let q2536 := Oom.L (q2511 + 1)
   let q2537 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2536 q2246)
   have q2550 := Oom.fuse_left _ _ _ _ _ _ q2372 (Oom.L q2511) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2551 := Oom.fuse_cancel _ _ _ _ _ _ q2550 q2536 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2552 := Oom.fuse_both _ _ _ _ _ _ q2551 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q2556 := fun (q2535 : Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q2202 → Oom.Miss true q2243 → Oom.Miss true q2490 → Oom.Miss true q2537 → False) (q2538 : Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2536 (Oom.dot (Int.ofNat 1) (Oom.L q2511) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2536 (Oom.dot (Int.ofNat 1)
     (Oom.L 1) Oom.dotZ))) → False) (q2539 : Oom.Miss true q437) (q2540 : Oom.Miss true q439) (q2541 : Oom.Miss true q553) (q2542 : Oom.Miss true q2202) (q2543 : Oom.Miss true q2243) (q2544 : Oom.Miss true q2490)
     (q2545 : Oom.Miss true q2512) (q2546 : Oom.Miss true q2244) => have q2548 := (fun (q2547 : Oom.Miss true q2537) => q2535 q2539 q2540 q2541 q2542 q2543 q2544 q2547 :); have q2555 := (fun (q2549 : Oom.Holds true q2537) =>
     have q2553 := (Oom.fuse_pos _ _ _ _ _ _ q2552 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2545 q2549 :); (q2538 q2553 (@Oom.fuse_pos _ _ _ _ q2537 q2244 (@Oom.fuse_both _ _ _ _ _ _
     (@Oom.fuse_cancel _ _ _ _ q2246 _ q2479 q2536 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 4))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2546 q2549) :) :); (Oom.pivot _ _ q2548 q2555 :)
   let q2558 := Nat.clog 2 (q6 + 1)
   let q2559 := Oom.L q2558
   let q2560 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2559 (Oom.dot (Int.ofNat 1) q2536 Oom.dotZ))
   have q2572 := Oom.fuse_right _ _ _ _ _ _ q2396 q2536 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2573 := Oom.fuse_cancel _ _ _ _ _ _ q2572 q2559 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2574 := Oom.fuse_both _ _ _ _ _ _ q2573 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q2577 := fun (q2557 : Oom.Miss false q2560 → False) (q2561 : Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q2202 → Oom.Miss true q2243 → Oom.Miss true q2490 → Oom.Miss true (Oom.dot
     (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2559 q2246)) → False) (q2562 : Oom.Miss true q437) (q2563 : Oom.Miss true q439) (q2564 : Oom.Miss true q553) (q2565 : Oom.Miss true q2202) (q2566 : Oom.Miss true q2243)
     (q2567 : Oom.Miss true q2490) (q2568 : Oom.Miss true q2537) => have q2570 := (fun (q2569 : Oom.Miss false q2560) => q2557 q2569 :); have q2576 := (fun (q2571 : Oom.Holds false q2560) => have q2575 := (Oom.fuse_pos _ _ _ _ _ _ q2574
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2568 q2571 :); (q2561 q2562 q2563 q2564 q2565 q2566 q2567 q2575 :) :); (Oom.pivot _ _ q2570 q2576 :)
   let q2579 := max q2486 q2558
   let q2580 := Oom.L q2579
   let q2581 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2580 q2246)
   have q2593 := Oom.fuse_left _ _ _ _ _ _ q2372 q2487 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2594 := Oom.fuse_cancel _ _ _ _ _ _ q2593 q2580 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2595 := Oom.fuse_both _ _ _ _ _ _ q2594 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q2597 := Oom.fuse_left _ _ _ _ _ _ q2372 q2559 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2598 := Oom.fuse_cancel _ _ _ _ _ _ q2597 q2580 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2599 := Oom.fuse_both _ _ _ _ _ _ q2598 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q2602 := fun (q2578 : Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q2202 → Oom.Miss true q2581 → Oom.Miss true q2243 → False) (q2582 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2580 (Oom.dot (Int.ofNat 1) q2487 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2580 (Oom.dot (Int.ofNat 1) q2559 Oom.dotZ))) → False) (q2583 : Oom.Miss true q437)
     (q2584 : Oom.Miss true q439) (q2585 : Oom.Miss true q553) (q2586 : Oom.Miss true q2202) (q2587 : Oom.Miss true q2243) (q2588 : Oom.Miss true q2490) (q2589 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.ofNat 1) q2559 q2246))) => have q2591 := (fun (q2590 : Oom.Miss true q2581) => q2578 q2583 q2584 q2585 q2586 q2590 q2587 :); have q2601 := (fun (q2592 : Oom.Holds true q2581) => have q2596 := (Oom.fuse_pos _ _ _ _ _ _ q2595
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2588 q2592 :); have q2600 := (Oom.fuse_pos _ _ _ _ _ _ q2599 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2589 q2592 :);
     (q2582 q2596 q2600 :) :); (Oom.pivot _ _ q2591 q2601 :)
   let q2604 := 16 * q2579
   let q2605 := Oom.L q2604
   let q2606 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q2605 q799)
   have q2617 := Oom.fuse_left _ _ _ _ _ _ q2157 (Oom.L 16) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2618 := Oom.fuse_left _ _ _ _ _ _ q2617 q2580 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2619 := Oom.fuse_cancel _ _ _ _ _ _ q2618 q2605 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2620 := Oom.fuse_both _ _ _ _ _ _ q2619 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q2624 := fun (q2603 : Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q553 → Oom.Miss true q2202 → Oom.Miss true q2606 → False) (q2607 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2605 (Oom.dot
     (Int.ofNat 1) q2580 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2605 Oom.dotZ)) → False) (q2608 : Oom.Miss true q437) (q2609 : Oom.Miss true q439)
     (q2610 : Oom.Miss true q553) (q2611 : Oom.Miss true q2202) (q2612 : Oom.Miss true q2581) (q2613 : Oom.Miss true q2243) => have q2615 := (fun (q2614 : Oom.Miss true q2606) => q2603 q2608 q2609 q2610 q2611 q2614 :); have q2623 := (fun
     (q2616 : Oom.Holds true q2606) => have q2621 := (Oom.fuse_pos _ _ _ _ _ _ q2620 rfl rfl rfl false _ q2612 q2616 :); (q2607 q2621 (@Oom.fuse_pos _ _ _ _ q2606 q2243 (@Oom.fuse_both _ _ _ _ _ q799
     (@Oom.fuse_cancel _ _ _ _ q799 q799 q2157 q2605 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2613 q2616) :) :); (Oom.pivot _ _ q2615 q2623 :)
   let q2626 := Oom.L (q12 + q2604)
   let q2627 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2626 q799)
   have q2637 := Oom.fuse_left _ _ _ _ _ _ q2157 q2198 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2638 := Oom.fuse_cancel _ _ _ _ _ _ q2637 q2626 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2639 := Oom.fuse_both _ _ _ _ _ _ q2638 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q2641 := Oom.fuse_left _ _ _ _ _ _ q2157 q2605 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2642 := Oom.fuse_cancel _ _ _ _ _ _ q2641 q2626 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2643 := Oom.fuse_both _ _ _ _ _ _ q2642 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q2646 := fun (q2625 : Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true q2627 → Oom.Miss true q553 → False) (q2628 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2626 (Oom.dot
     (Int.ofNat 1) q2198 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2626 (Oom.dot (Int.ofNat 1) q2605 Oom.dotZ))) → False) (q2629 : Oom.Miss true q437) (q2630 : Oom.Miss true q439)
     (q2631 : Oom.Miss true q553) (q2632 : Oom.Miss true q2202) (q2633 : Oom.Miss true q2606) => have q2635 := (fun (q2634 : Oom.Miss true q2627) => q2625 q2629 q2630 q2634 q2631 :); have q2645 := (fun (q2636 : Oom.Holds true q2627) =>
     have q2640 := (Oom.fuse_pos _ _ _ _ _ _ q2639 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2632 q2636 :); have q2644 := (Oom.fuse_pos _ _ _ _ _ _ q2643 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q2633 q2636 :); (q2628 q2640 q2644 :) :); (Oom.pivot _ _ q2635 q2645 :)
   let q2648 := peak fun (i : Fin q3 × Fin f.b) => q12 + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Fin f.b → Fin f.b) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin
     (spool f) → Bool)) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin (spool f) → Bool)) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => f.w * i.1.val) (span fun
     (s : (Fin f.b → Fin f.b) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin (spool f) → Bool)) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin
     (spool f) → Bool)) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => pop (s.2.1 i.2).1)
   let q2649 := Oom.L q2648
   let q2650 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2649 (Oom.dot (Int.ofNat 1) q2626 Oom.dotZ))
   have q2659 := Oom.fuse_right _ _ _ _ _ _ q1401 q2626 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2660 := Oom.fuse_cancel _ _ _ _ _ _ q2659 q2649 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2661 := Oom.fuse_both _ _ _ _ _ _ q2660 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q2664 := fun (q2647 : Oom.Miss false q2650 → False) (q2651 : Oom.Miss true q437 → Oom.Miss true q439 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2649 q799)) → Oom.Miss true q553 → False)
     (q2652 : Oom.Miss true q437) (q2653 : Oom.Miss true q439) (q2654 : Oom.Miss true q2627) (q2655 : Oom.Miss true q553) => have q2657 := (fun (q2656 : Oom.Miss false q2650) => q2647 q2656 :); have q2663 := (fun
     (q2658 : Oom.Holds false q2650) => have q2662 := (Oom.fuse_pos _ _ _ _ _ _ q2661 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2654 q2658 :); (q2651 q2652 q2653 q2662 q2655 :) :); (Oom.pivot _ _ q2657 q2663 :)
   have q2680 := fun (q2665 : Fin q3 × Fin f.b) => have q2667 := (Nat.le_trans (Nat.le_of_lt (@Oom.fin_lt q3 q2665.1)) (Nat.le_refl q3) :); have q2668 := (fun (q2666 : (Fin f.b → Fin f.b) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin
     (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin (spool f) → Bool)) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin (spool f) → Bool)) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) =>
     Oom.Push.mul _ _ _ _ (Nat.le_refl f.w) q2667 :); have q2669 := (Oom.Push.add _ _ _ _ (peak_le q2668) (Nat.le_refl 1) :); have q2670 := (@Eq.refl ℕ (Nat.clog (OfNat.ofNat (nat_lit 2)) ((peak fun
     (s : (Fin f.b → Fin f.b) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin (spool f) → Bool)) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin
     (spool f) → Bool)) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => f.w * q2665.1.val) + OfNat.ofNat (nat_lit 1))) :); have q2671 := (Oom.eq_le (span fun (s : (Fin f.b → Fin f.b) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin
     (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin (spool f) → Bool)) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin (spool f) → Bool)) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) =>
     f.w * q2665.1.val) _ q2670 :); have q2674 := (fun (q2672 : (Fin f.b → Fin f.b) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin (spool f) → Bool)) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin
     (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin (spool f) → Bool)) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => have q2673 := (@pop_le _ (@Finite.instProd _ _ (@Finite.instProd _ _ (@Finite.of_fintype _ _) (@Euc.Frame.finite _ _))
     (@Finite.of_fintype _ _)) ((q2672.2.1 q2665.2).1) :); (Nat.le_trans q2673 (Nat.le_refl q6) :) :); have q2675 := (Oom.Push.add _ _ _ _ (peak_le q2674) (Nat.le_refl 1) :); have q2676 := (@Eq.refl ℕ (Nat.clog (OfNat.ofNat (nat_lit 2))
     ((peak fun (s : (Fin f.b → Fin f.b) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin (spool f) → Bool)) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin
     (spool f) → Bool)) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => pop (s.2.1 q2665.2).1) + OfNat.ofNat (nat_lit 1))) :); have q2677 := (Oom.eq_le (span fun (s : (Fin f.b → Fin f.b) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin
     (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin (spool f) → Bool)) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin (spool f) → Bool)) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => pop
     (s.2.1 q2665.2).1) _ q2676 :); have q2678 := (Oom.Push.maxi _ _ _ _ (Nat.le_trans q2671 (Oom.Push.cLog _ _ q2669)) (Nat.le_trans q2677 (Oom.Push.cLog _ _ q2675)) :); (Oom.Push.add _ _ _ _ (Nat.le_refl q12) (Oom.Push.mul _ _ _ _
     (Nat.le_refl 16) q2678) :)
   let q2682 := Oom.L (q794 * q2648)
   let q2683 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2682 q552)
   let q2685 := Oom.dot (Int.ofNat 1) q795 Oom.dotZ
   have q2693 := Oom.fuse_left _ _ _ _ _ _ q2156 q795 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2694 := Oom.fuse_left _ _ _ _ _ _ q2693 q2649 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2695 := Oom.fuse_cancel _ _ _ _ _ _ q2694 q2682 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2696 := Oom.fuse_both _ _ _ _ _ _ q2695 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q2700 := fun (q2681 : Oom.Miss true q437 → Oom.Miss true q2683 → Oom.Miss true q439 → False) (q2684 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2682 (Oom.dot
     (Int.ofNat 1) q2649 q2685))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2682 Oom.dotZ)) → False) (q2686 : Oom.Miss true q437) (q2687 : Oom.Miss true q439) (q2688 : Oom.Miss true (Oom.dot
     (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2649 q799))) (q2689 : Oom.Miss true q553) => have q2691 := (fun (q2690 : Oom.Miss true q2683) => q2681 q2686 q2690 q2687 :); have q2699 := (fun (q2692 : Oom.Holds true q2683) =>
     have q2697 := (Oom.fuse_pos _ _ _ _ _ _ q2696 rfl rfl rfl false _ q2688 q2692 :); (q2684 q2697 (@Oom.fuse_pos _ _ _ _ q2683 q553 (@Oom.fuse_both _ _ _ _ _ q552 (@Oom.fuse_cancel _ _ _ _ q552 q552 q2156 q2682 _ _ (@Eq.refl ℤ
     (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q2689 q2692) :) :); (Oom.pivot _ _ q2691 q2699 :)
   let q2702 := Oom.L q13
   let q2703 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2702 (Oom.dot (Int.ofNat 1) q2682 Oom.dotZ))
   let q2705 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2702 q552)
   have q2712 := Oom.fuse_right _ _ _ _ _ _ q1400 q2682 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2713 := Oom.fuse_cancel _ _ _ _ _ _ q2712 q2702 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2714 := Oom.fuse_both _ _ _ _ _ _ q2713 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q2717 := fun (q2701 : Oom.Miss false q2703 → False) (q2704 : Oom.Miss true q437 → Oom.Miss true q2705 → Oom.Miss true q439 → False) (q2706 : Oom.Miss true q437) (q2707 : Oom.Miss true q2683) (q2708 : Oom.Miss true q439) =>
     have q2710 := (fun (q2709 : Oom.Miss false q2703) => q2701 q2709 :); have q2716 := (fun (q2711 : Oom.Holds false q2703) => have q2715 := (Oom.fuse_pos _ _ _ _ _ _ q2714 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q2707 q2711 :); (q2704 q2706 q2715 q2708 :) :); (Oom.pivot _ _ q2710 q2716 :)
   have q2718 := Oom.fuse_right _ _ _ _ _ _ q59 q2682 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2719 := Oom.fuse_left _ _ _ _ _ _ q2718 (@Oom.L (@Finset.sum (Fin q3 × Fin f.b) ℕ _ (@Finset.univ (Fin q3 × Fin f.b) (Fintype.ofFinite (Fin q3 × Fin f.b))) (fun (i : Fin q3 × Fin f.b) => q12 + OfNat.ofNat (nat_lit 16) * max (span
     fun (s : (Fin f.b → Fin f.b) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin (spool f) → Bool)) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin
     (spool f) → Bool)) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => f.w * i.1.val) (span fun (s : (Fin f.b → Fin f.b) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin
     (spool f) → Bool)) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin (spool f) → Bool)) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => pop (s.2.1 i.2).1)))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2720 := Oom.fuse_cancel _ _ _ _ _ _ q2719 q2702 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2721 := Oom.fuse_both _ _ _ _ _ _ q2720 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2722 := Oom.fuse_cancel _ _ _ _ _ _ q65 q2682 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2723 := Oom.fuse_cancel _ _ _ _ _ _ q2722 (@Oom.L (@Finset.sum (Fin q3 × Fin f.b) ℕ _ (@Finset.univ (Fin q3 × Fin f.b) (Fintype.ofFinite (Fin q3 × Fin f.b))) (fun (i : Fin q3 × Fin f.b) => q12 + OfNat.ofNat (nat_lit 16) * max (span
     fun (s : (Fin f.b → Fin f.b) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin (spool f) → Bool)) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin
     (spool f) → Bool)) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => f.w * i.1.val) (span fun (s : (Fin f.b → Fin f.b) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin
     (spool f) → Bool)) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin (spool f) → Bool)) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => pop (s.2.1 i.2).1)))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2724 := Oom.fuse_both _ _ _ _ _ _ q2723 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2725 := @Oom.sum_bound (Fin q3 × Fin f.b) (Fintype.ofFinite (Fin q3 × Fin f.b)) (fun (i : Fin q3 × Fin f.b) => q12 + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Fin f.b → Fin f.b) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin
     (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin (spool f) → Bool)) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin (spool f) → Bool)) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => f.w * i.1.val)
     (span fun (s : (Fin f.b → Fin f.b) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin (spool f) → Bool)) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin
     (spool f) → Bool)) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => pop (s.2.1 i.2).1))
   have q2726 := Oom.FM.Forward.toHolds _ (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Fin q3 × Fin f.b) ℕ _ (@Finset.univ (Fin q3 × Fin f.b) (Fintype.ofFinite (Fin q3 × Fin f.b))) (fun
     (i : Fin q3 × Fin f.b) => q12 + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Fin f.b → Fin f.b) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin
     (spool f) → Bool)) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin (spool f) → Bool)) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => f.w * i.1.val) (span fun
     (s : (Fin f.b → Fin f.b) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin (spool f) → Bool)) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin
     (spool f) → Bool)) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => pop (s.2.1 i.2).1)))) (Oom.dot (Int.ofNat 1) q2682 Oom.dotZ))) (Oom.Laws.L_leRow _ _ q2725)
   have q2727 := Oom.fuse_pos _ _ _ _ _ _ q2724 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2726
   have q2728 := Oom.fuse_neg _ _ _ _ _ _ q2721 rfl rfl rfl false false q2727
   have q2729 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) q2702 (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum (Fin q3 × Fin f.b) ℕ _ (@Finset.univ (Fin q3 × Fin f.b) (Fintype.ofFinite
     (Fin q3 × Fin f.b))) (fun (i : Fin q3 × Fin f.b) => q12 + OfNat.ofNat (nat_lit 16) * max (span fun (s : (Fin f.b → Fin f.b) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin
     (spool f) → Bool)) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin (spool f) → Bool)) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => f.w * i.1.val) (span fun
     (s : (Fin f.b → Fin f.b) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin (spool f) → Bool)) × (Fin f.b → ((Fin q5 × g.F.Site) × Fin (spool f) → Prop) × ((Fin q5 × g.F.Site) × Fin
     (spool f) → Bool)) × (Fin q3 × Fin f.b → Fin q3 × Fin f.b)) => pop (s.2.1 i.2).1)))) Oom.dotZ)))) _ (@Oom.Laws.L_leRow q13 _ (@Oom.eq_le q13 _ rfl)) q2728
   let q2731 := Oom.L q19
   let q2732 := Oom.dot (Int.ofNat 1) q549 (Oom.dot (Int.ofNat 104) q155 (Oom.dot (Int.ofNat 10000) q101 q796))
   let q2733 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2731 q2732)
   have q2741 := Oom.fuse_both _ _ _ _ _ _ q819 q101 (Int.negSucc 49999) (Int.ofNat 10000) (Int.negSucc 39999) rfl
   have q2742 := Oom.fuse_cancel _ _ _ _ _ _ q2741 q155 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q2743 := Oom.fuse_cancel _ _ _ _ _ _ q2742 q549 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2744 := Oom.fuse_cancel _ _ _ _ _ _ q2743 q2731 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2745 := Oom.fuse_both _ _ _ _ _ _ q2744 Oom.dotU (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 3) rfl
   have q2748 := fun (q2730 : Oom.Miss false q2733 → False) (q2734 : Oom.Miss true q437 → Oom.Miss true q2705 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q2731 q552)) → False) (q2735 : Oom.Miss true q437)
     (q2736 : Oom.Miss true q2705) (q2737 : Oom.Miss true q439) => have q2739 := (fun (q2738 : Oom.Miss false q2733) => q2730 q2738 :); have q2747 := (fun (q2740 : Oom.Holds false q2733) =>
     have q2746 := (Oom.fuse_pos _ _ _ _ _ _ q2745 rfl rfl rfl true _ q2737 q2740 :); (q2734 q2735 q2736 q2746 :) :); (Oom.pivot _ _ q2739 q2747 :)
   have q2749 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q19))
   let q2750 := Oom.L q18
   have q2751 := Oom.fuse_right _ _ _ _ _ _ q855 q101 (Int.ofNat 10000) (Int.negSucc 9999) rfl
   have q2752 := Oom.fuse_right _ _ _ _ _ _ q2751 q155 (Int.ofNat 104) (Int.negSucc 103) (@Eq.refl ℤ (Int.negSucc 103))
   have q2753 := Oom.fuse_right _ _ _ _ _ _ q2752 q549 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2754 := Oom.fuse_left _ _ _ _ _ _ q2753 q2750 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2755 := Oom.fuse_cancel _ _ _ _ _ _ q2754 q2731 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2756 := Oom.fuse_both _ _ _ _ _ _ q2755 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2757 := Oom.fuse_cancel _ _ _ _ _ _ q978 q101 (Int.negSucc 9999) (Int.ofNat 10000) rfl
   have q2758 := Oom.fuse_cancel _ _ _ _ _ _ q2757 q155 (Int.negSucc 103) (Int.ofNat 104) (@Eq.refl ℤ (Int.ofNat 0))
   have q2759 := Oom.fuse_cancel _ _ _ _ _ _ q2758 q549 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2760 := Oom.fuse_cancel _ _ _ _ _ _ q2759 q2750 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2761 := Oom.fuse_both _ _ _ _ _ _ q2760 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q2762 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q18))
   let q2764 := peak fun (i : Fin q3 × Fin f.b) => q15
   let q2765 := Oom.L (q794 * q2764)
   let q2766 := Oom.L q2764
   have q2769 := fun (q2763 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2765 (Oom.dot (Int.ofNat 1) q2766 q2685)))) (q2767 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2765 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q794 q2764 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2765 _ _ _ (@Oom.Order.step _ _ q795 q2766 _ q2685 rfl) rfl) q2763) q2767
   have q2770 := Oom.fuse_left _ _ _ _ _ _ q2753 q795 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2771 := Oom.fuse_left _ _ _ _ _ _ q2770 q2766 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2772 := Oom.fuse_cancel _ _ _ _ _ _ q2771 q2765 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2773 := Oom.fuse_both _ _ _ _ _ _ q2772 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2774 := Oom.fuse_left _ _ _ _ _ _ q568 q71 (Int.negSucc 19999) (Int.negSucc 19999) rfl
   have q2775 := Oom.fuse_cancel _ _ _ _ _ _ q2774 q101 (Int.negSucc 9999) (Int.ofNat 10000) rfl
   have q2776 := Oom.fuse_cancel _ _ _ _ _ _ q2775 q155 (Int.negSucc 103) (Int.ofNat 104) (@Eq.refl ℤ (Int.ofNat 0))
   have q2777 := Oom.fuse_cancel _ _ _ _ _ _ q2776 q549 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2778 := Oom.fuse_left _ _ _ _ _ _ q2777 q795 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2779 := Oom.fuse_cancel _ _ _ _ _ _ q2778 q2766 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2780 := Oom.fuse_both _ _ _ _ _ _ q2779 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2782 := fun (q2781 : Fin q3 × Fin f.b) => Nat.le_refl q15
   let q2783 := Oom.L q15
   have q2784 := Oom.fuse_right _ _ _ _ _ _ q59 q101 (Int.ofNat 10000) (Int.negSucc 9999) rfl
   have q2785 := Oom.fuse_right _ _ _ _ _ _ q2784 q155 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q2786 := Oom.fuse_right _ _ _ _ _ _ q2785 q549 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2787 := Oom.fuse_left _ _ _ _ _ _ q2786 q2783 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2788 := Oom.fuse_cancel _ _ _ _ _ _ q2787 q2766 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2789 := Oom.fuse_both _ _ _ _ _ _ q2788 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2790 := Oom.fuse_cancel _ _ _ _ _ _ q65 q101 (Int.negSucc 9999) (Int.ofNat 10000) rfl
   have q2791 := Oom.fuse_cancel _ _ _ _ _ _ q2790 q155 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q2792 := Oom.fuse_cancel _ _ _ _ _ _ q2791 q549 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2793 := Oom.fuse_cancel _ _ _ _ _ _ q2792 q2783 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2794 := Oom.fuse_both _ _ _ _ _ _ q2793 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2795 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q15))
   let q2797 := Oom.L q14
   let q2798 := Oom.L (c.S ^ shield 10000)
   have q2801 := fun (q2796 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2797 (Oom.dot (Int.ofNat 1) q2798 (Oom.dot (Int.ofNat 1) q1153 Oom.dotZ))))) (q2799 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q2797 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q14)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2797 _ _ _ (@Oom.Order.step _ _ q1153 q2798 _ _ rfl) rfl) q2796) q2799
   have q2802 := Oom.fuse_left _ _ _ _ _ _ q2786 q1153 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2803 := Oom.fuse_left _ _ _ _ _ _ q2802 q2798 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2804 := Oom.fuse_cancel _ _ _ _ _ _ q2803 q2797 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2805 := Oom.fuse_both _ _ _ _ _ _ q2804 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2806 := Oom.fuse_left _ _ _ _ _ _ q2790 q155 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q2807 := Oom.fuse_left _ _ _ _ _ _ q2806 q549 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2808 := Oom.fuse_left _ _ _ _ _ _ q2807 q1153 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2809 := Oom.fuse_cancel _ _ _ _ _ _ q2808 q2798 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2810 := Oom.fuse_both _ _ _ _ _ _ q2809 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2811 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.S ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
   have q2812 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
   have q2813 := Oom.fuse_right _ _ _ _ _ _ q2812 q101 (Int.ofNat 10000) (Int.negSucc 0) rfl
   have q2814 := Oom.fuse_left _ _ _ _ _ _ q2813 q1578 (Int.ofNat 10000) (Int.ofNat 1) rfl
   have q2815 := Oom.fuse_cancel _ _ _ _ _ _ q2814 q2798 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2816 := Oom.fuse_both _ _ _ _ _ _ q2815 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2817 := Oom.fuse_neg _ _ _ _ _ _ q2816 rfl rfl rfl false false q1600
   have q2818 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
   have q2819 := Oom.fuse_right _ _ _ _ _ _ q2818 q71 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999) rfl
   have q2820 := Oom.fuse_cancel _ _ _ _ _ _ q2819 q101 (Int.negSucc 9999) (Int.ofNat 1) rfl
   have q2821 := Oom.fuse_both _ _ _ _ _ _ q2820 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2822 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000) (Int.ofNat 1)
   have q2823 := Oom.fuse_right _ _ _ _ _ _ q2822 q40 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) rfl
   have q2824 := Oom.fuse_cancel _ _ _ _ _ _ q2823 q71 (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2825 := Oom.fuse_both _ _ _ _ _ _ q2824 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2826 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q2827 := Oom.fuse_cancel _ _ _ _ _ _ q2826 q40 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2828 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q2829 := Oom.fuse_both _ _ _ _ _ _ q2827 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2828
   have q2830 := Oom.fuse_pos _ _ _ _ _ _ q2829 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q900
   have q2831 := Oom.fuse_pos _ _ _ _ _ _ q2825 rfl rfl rfl true _ q2830 q905
   have q2832 := Oom.fuse_pos _ _ _ _ _ _ q2821 rfl rfl rfl true _ q2831 q1234
   have q2833 := Oom.fuse_cancel _ _ _ _ _ _ q2784 q2798 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2834 := Oom.fuse_both _ _ _ _ _ _ q2833 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2835 := Oom.fuse_neg _ _ _ _ _ _ q2834 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2832
   have q2836 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2798 (Oom.dot (Int.ofNat 10000) q1578 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2798 Oom.dotZ))) _ q2811 q2817 q2835
   have q2837 := Oom.fuse_pos _ _ _ _ _ _ q2810 rfl rfl rfl true _ q1259 (Oom.FM.Forward.toHolds _ _ q2836)
   have q2838 := Oom.fuse_neg _ _ _ _ _ _ q2805 rfl rfl rfl false false q2837
   have q2839 := Oom.fuse_left _ _ _ _ _ _ q65 q101 (Int.negSucc 9999) (Int.negSucc 9999) rfl
   have q2840 := Oom.fuse_left _ _ _ _ _ _ q2839 q155 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q2841 := Oom.fuse_cancel _ _ _ _ _ _ q2840 q549 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2842 := Oom.fuse_both _ _ _ _ _ _ q2841 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2843 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000010000) (Int.ofNat 1)
   have q2844 := Oom.fuse_right _ _ _ _ _ _ q2843 q71 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 104000000000000009999999999999999999999999999999999999999) rfl
   have q2845 := Oom.fuse_cancel _ _ _ _ _ _ q2844 q101 (Int.negSucc 104000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2846 := Oom.fuse_both _ _ _ _ _ _ q2845 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2847 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000010000000000000000000000000000000000000000) (Int.ofNat 1)
   have q2848 := @Eq.refl ℤ (Int.negSucc 104000000000000009999999999999999999999999999999999999999999999999999999999)
   have q2849 := Oom.fuse_right _ _ _ _ _ _ q2847 q40 (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000009999999999999999999999999999999999999999999999999999999999) q2848
   have q2850 := Oom.fuse_cancel _ _ _ _ _ _ q2849 q71 (Int.negSucc 104000000000000009999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2851 := Oom.fuse_both _ _ _ _ _ _ q2850 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2852 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000010000000000000000000000000000000000000000000000000000000000) (Int.ofNat 104000000000000010000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q2853 := Oom.fuse_cancel _ _ _ _ _ _ q2852 q40 (Int.negSucc 104000000000000009999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2854 := @Eq.refl ℤ (Int.negSucc 104000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q2855 := Oom.fuse_both _ _ _ _ _ _ q2853 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q2854
   have q2856 := Oom.fuse_pos _ _ _ _ _ _ q2855 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q900
   have q2857 := Oom.fuse_pos _ _ _ _ _ _ q2851 rfl rfl rfl true _ q2856 q905
   have q2858 := Oom.fuse_pos _ _ _ _ _ _ q2846 rfl rfl rfl true _ q2857 q1234
   have q2859 := Oom.fuse_both _ _ _ _ _ _ q1215 q101 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000009999) rfl
   have q2860 := Oom.fuse_cancel _ _ _ _ _ _ q2859 q155 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q2861 := Oom.fuse_both _ _ _ _ _ _ q2860 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2862 := Oom.fuse_pos _ _ _ _ _ _ q2861 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2858 q1236
   have q2863 := Oom.fuse_pos _ _ _ _ _ _ q2842 rfl rfl rfl true _ q2862 q1248
   have q2864 := Oom.fuse_cancel _ _ _ _ _ _ q2786 q2797 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2865 := Oom.fuse_both _ _ _ _ _ _ q2864 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2866 := Oom.fuse_neg _ _ _ _ _ _ q2865 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2863
   have q2867 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2801 q2838 q2866)
   have q2868 := Oom.fuse_cancel _ _ _ _ _ _ q2792 q2797 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2869 := Oom.fuse_both _ _ _ _ _ _ q2868 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2870 := Oom.fuse_pos _ _ _ _ _ _ q2869 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2867
   have q2871 := Oom.fuse_left _ _ _ _ _ _ q2786 q2797 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2872 := Oom.fuse_cancel _ _ _ _ _ _ q2871 q2783 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2873 := Oom.fuse_both _ _ _ _ _ _ q2872 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2874 := Oom.fuse_neg _ _ _ _ _ _ q2873 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2870
   have q2875 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2783 (Oom.dot (Int.ofNat 1) q2797 Oom.dotZ)))) _ _ (And.right q2795) q2874 (@Oom.FM.Forward.constImp _ _ q2232)
   have q2876 := Oom.fuse_pos _ _ _ _ _ _ q2794 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2875)
   have q2877 := Oom.fuse_neg _ _ _ _ _ _ q2789 rfl rfl rfl false false q2876
   have q2878 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2766 (Oom.dot (Int.ofNat 1) q2783 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q2782)) q2877
   have q2879 := Oom.fuse_pos _ _ _ _ _ _ q2780 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ q797 _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q796 _ q978 q795 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ q797 q983)) (Oom.FM.Forward.toHolds _ _ q2878)
   have q2880 := Oom.fuse_neg _ _ _ _ _ _ q2773 rfl rfl rfl false false q2879
   have q2881 := Oom.fuse_left _ _ _ _ _ _ q2774 q101 (Int.negSucc 9999) (Int.negSucc 9999) rfl
   have q2882 := Oom.fuse_left _ _ _ _ _ _ q2881 q155 (Int.negSucc 103) (Int.negSucc 103) (@Eq.refl ℤ (Int.negSucc 103))
   have q2883 := Oom.fuse_cancel _ _ _ _ _ _ q2882 q549 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2884 := Oom.fuse_both _ _ _ _ _ _ q2883 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2885 := Oom.fuse_left _ _ _ _ _ _ q1215 (Oom.V q24) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2886 := Oom.fuse_left _ _ _ _ _ _ q2885 q71 (Int.negSucc 19999) (Int.negSucc 19999) rfl
   have q2887 := Oom.fuse_both _ _ _ _ _ _ q2886 q101 (Int.negSucc 9999) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000009999) rfl
   have q2888 := Oom.fuse_cancel _ _ _ _ _ _ q2887 q155 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2889 := Oom.fuse_both _ _ _ _ _ _ q2888 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2890 := Oom.fuse_left _ _ _ _ _ _ q2843 (Oom.V q24) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2891 := Oom.fuse_both _ _ _ _ _ _ q2890 q71 (Int.negSucc 19999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 104000000000000010000000000000000000000000000000000019999) rfl
   have q2892 := Oom.fuse_cancel _ _ _ _ _ _ q2891 q101 (Int.negSucc 104000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2893 := Oom.fuse_both _ _ _ _ _ _ q2892 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2894 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000010000000000000000000000000000000000020000) (Int.ofNat 1)
   have q2895 := Oom.fuse_left _ _ _ _ _ _ q2894 (Oom.V q24) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2896 := @Eq.refl ℤ (Int.negSucc 104000000000000010000000000000000000000000000000000019999999999999999999999)
   have q2897 := Oom.fuse_right _ _ _ _ _ _ q2895 q40 (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000010000000000000000000000000000000000019999999999999999999999) q2896
   have q2898 := Oom.fuse_cancel _ _ _ _ _ _ q2897 q71 (Int.negSucc 104000000000000010000000000000000000000000000000000019999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2899 := Oom.fuse_both _ _ _ _ _ _ q2898 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2900 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000010000000000000000000000000000000000020000000000000000000000) (Int.ofNat 1)
   have q2901 := Oom.fuse_left _ _ _ _ _ _ q2900 (Oom.V q24) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2902 := Oom.fuse_cancel _ _ _ _ _ _ q2901 q40 (Int.negSucc 104000000000000010000000000000000000000000000000000019999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2903 := @Eq.refl ℤ (Int.negSucc 104000000000000010000000000000000000000000000000000020000000000000000000000000000000000000000)
   have q2904 := Oom.fuse_both _ _ _ _ _ _ q2902 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000010000000000000000000000000000000000020000000000000000000000000000000000000000) q2903
   have q2905 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000010000000000000000000000000000000000020000000000000000000000000000000000000001)
   have q2906 := Oom.fuse_cancel _ _ _ _ _ _ q2905 (Oom.V q24) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2907 := Oom.fuse_both _ _ _ _ _ _ q2906 Oom.dotU (Int.negSucc 104000000000000010000000000000000000000000000000000020000000000000000000000000000000000000000) (Int.ofNat 0) (Int.negSucc 0) q2903
   have q2908 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor q24)
   have q2909 := Oom.fuse_pos _ _ _ _ _ _ q2907 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2908
   have q2910 := Oom.fuse_pos _ _ _ _ _ _ q2904 rfl rfl rfl true _ q2909 q900
   have q2911 := Oom.fuse_pos _ _ _ _ _ _ q2899 rfl rfl rfl true _ q2910 q905
   have q2912 := Oom.fuse_pos _ _ _ _ _ _ q2893 rfl rfl rfl true _ q2911 q1234
   have q2913 := Oom.fuse_pos _ _ _ _ _ _ q2889 rfl rfl rfl true _ q2912 q1236
   have q2914 := Oom.fuse_pos _ _ _ _ _ _ q2884 rfl rfl rfl true _ q2913 q1248
   have q2915 := Oom.fuse_cancel _ _ _ _ _ _ q2753 q2765 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2916 := Oom.fuse_both _ _ _ _ _ _ q2915 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2917 := Oom.fuse_neg _ _ _ _ _ _ q2916 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2914
   have q2918 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q2769 q2880 q2917)
   have q2919 := Oom.fuse_cancel _ _ _ _ _ _ q2759 q2765 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2920 := Oom.fuse_both _ _ _ _ _ _ q2919 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2921 := Oom.fuse_pos _ _ _ _ _ _ q2920 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2918
   let q2922 := @Oom.L (@Finset.sum (Fin q3 × Fin f.b) ℕ _ (@Finset.univ (Fin q3 × Fin f.b) (Fintype.ofFinite (Fin q3 × Fin f.b))) (fun i => q15))
   have q2923 := Oom.fuse_left _ _ _ _ _ _ q2753 q2765 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2924 := Oom.fuse_cancel _ _ _ _ _ _ q2923 q2922 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2925 := Oom.fuse_both _ _ _ _ _ _ q2924 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2926 := Oom.fuse_neg _ _ _ _ _ _ q2925 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2921
   have q2927 := @Oom.sum_bound (Fin q3 × Fin f.b) (Fintype.ofFinite (Fin q3 × Fin f.b)) (fun i => q15)
   have q2928 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2922 (Oom.dot (Int.ofNat 1) q2765 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2927) q2926
   have q2929 := Oom.fuse_cancel _ _ _ _ _ _ q2759 q2922 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2930 := Oom.fuse_both _ _ _ _ _ _ q2929 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2931 := Oom.fuse_pos _ _ _ _ _ _ q2930 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2928)
   let q2932 := Oom.L q16
   have q2933 := Oom.fuse_left _ _ _ _ _ _ q2753 q2922 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2934 := Oom.fuse_cancel _ _ _ _ _ _ q2933 q2932 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2935 := Oom.fuse_both _ _ _ _ _ _ q2934 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2936 := Oom.fuse_neg _ _ _ _ _ _ q2935 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2931
   have q2937 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2932 (Oom.dot (Int.ofNat 1) q2922 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q16 _ (@Oom.eq_le q16 _ rfl)) q2936
   have q2938 := Oom.fuse_cancel _ _ _ _ _ _ q2759 q2932 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2939 := Oom.fuse_both _ _ _ _ _ _ q2938 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2940 := Oom.fuse_pos _ _ _ _ _ _ q2939 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2937)
   have q2941 := Oom.fuse_left _ _ _ _ _ _ q2753 q2932 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2942 := Oom.fuse_cancel _ _ _ _ _ _ q2941 q2750 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2943 := Oom.fuse_both _ _ _ _ _ _ q2942 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2944 := Oom.fuse_neg _ _ _ _ _ _ q2943 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2940
   have q2945 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q17))
   let q2946 := Oom.L q17
   let q2947 := Oom.dot (Int.ofNat 1) q2932 Oom.dotZ
   have q2948 := Oom.fuse_cancel _ _ _ _ _ _ q2941 q2946 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2949 := Oom.fuse_both _ _ _ _ _ _ q2948 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2950 := Oom.fuse_neg _ _ _ _ _ _ q2949 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2940
   have q2951 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2946 q2732))) _ q2232
   have q2952 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2946 q2947))) _ _ (And.left q2945) q2950 q2951
   have q2953 := Oom.fuse_cancel _ _ _ _ _ _ q2759 q2946 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2954 := Oom.fuse_both _ _ _ _ _ _ q2953 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2955 := Oom.fuse_pos _ _ _ _ _ _ q2954 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2952)
   have q2956 := Oom.fuse_left _ _ _ _ _ _ q2753 q2946 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2957 := Oom.fuse_cancel _ _ _ _ _ _ q2956 q2750 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2958 := Oom.fuse_both _ _ _ _ _ _ q2957 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2959 := Oom.fuse_neg _ _ _ _ _ _ q2958 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2955
   have q2960 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2750 q2947))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2750 (Oom.dot
     (Int.ofNat 1) q2946 Oom.dotZ)))) _ q2762 q2944 q2959
   have q2961 := Oom.fuse_pos _ _ _ _ _ _ q2761 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2960)
   have q2962 := Oom.fuse_neg _ _ _ _ _ _ q2756 rfl rfl rfl false false q2961
   have q2963 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2731 (Oom.dot (Int.ofNat 1) q2750 Oom.dotZ)))) _ _ (And.right q2749) q2962 (@Oom.FM.Forward.constImp _ _ q2232)
   let q2965 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q20) q552)
   have q2973 := Oom.fuse_left _ _ _ _ _ _ q2156 q2702 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2974 := Oom.fuse_cancel _ _ _ _ _ _ q2973 (Oom.L q20) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2975 := Oom.fuse_both _ _ _ _ _ _ q2974 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q2977 := Oom.fuse_left _ _ _ _ _ _ q2156 q2731 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2978 := Oom.fuse_cancel _ _ _ _ _ _ q2977 (Oom.L q20) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2979 := Oom.fuse_both _ _ _ _ _ _ q2978 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q2982 := fun (q2964 : Oom.Miss true q2965 → Oom.Miss true q437 → False) (q2966 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q20) (Oom.dot (Int.ofNat 1) q2702 Oom.dotZ))) → Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q20) (Oom.dot (Int.ofNat 1) q2731 Oom.dotZ))) → False) (q2967 : Oom.Miss true q437) (q2968 : Oom.Miss true q2705) (q2969 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
     (Int.ofNat 1) q2731 q552))) => have q2971 := (fun (q2970 : Oom.Miss true q2965) => q2964 q2970 q2967 :); have q2981 := (fun (q2972 : Oom.Holds true q2965) => have q2976 := (Oom.fuse_pos _ _ _ _ _ _ q2975 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2968 q2972 :); have q2980 := (Oom.fuse_pos _ _ _ _ _ _ q2979 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2969 q2972 :); (q2966 q2976 q2980 :) :);
     (Oom.pivot _ _ q2971 q2981 :)
   let q2984 := Oom.L q21
   let q2985 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2984 (Oom.dot (Int.ofNat 1) q549 (Oom.dot (Int.ofNat 104) q155 (Oom.dot (Int.ofNat 20000) q101 q25))))
   have q2992 := Oom.fuse_both _ _ _ _ _ _ q818 q101 (Int.negSucc 49999) (Int.ofNat 20000) (Int.negSucc 29999) rfl
   have q2993 := Oom.fuse_cancel _ _ _ _ _ _ q2992 q155 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q2994 := Oom.fuse_cancel _ _ _ _ _ _ q2993 q549 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2995 := Oom.fuse_cancel _ _ _ _ _ _ q2994 q2984 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2996 := Oom.fuse_both _ _ _ _ _ _ q2995 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q2999 := fun (q2983 : Oom.Miss false q2985 → False) (q2986 : Oom.Miss true q2965 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q2984 q552)) → False) (q2987 : Oom.Miss true q2965)
     (q2988 : Oom.Miss true q437) => have q2990 := (fun (q2989 : Oom.Miss false q2985) => q2983 q2989 :); have q2998 := (fun (q2991 : Oom.Holds false q2985) => have q2997 := (Oom.fuse_pos _ _ _ _ _ _ q2996 rfl rfl rfl true _ q2988 q2991 :);
     (q2986 q2987 q2997 :) :); (Oom.pivot _ _ q2990 q2998 :)
   let q3001 := Oom.L (c.S ^ shield 20000)
   let q3002 := Oom.L (Focus.hop f)
   have q3005 := fun (q3000 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2984 (Oom.dot (Int.ofNat 1) q3001 (Oom.dot (Int.ofNat 1) q3002 Oom.dotZ))))) (q3003 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q2984 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q21)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2984 _ _ _ (@Oom.Order.step _ _ q3002 q3001 _ _ rfl) rfl) q3000) q3003
   have q3006 := Oom.fuse_right _ _ _ _ _ _ q854 q101 (Int.ofNat 20000) (Int.negSucc 19999) rfl
   have q3007 := Oom.fuse_right _ _ _ _ _ _ q3006 q155 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q3008 := Oom.fuse_right _ _ _ _ _ _ q3007 q549 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3009 := Oom.fuse_left _ _ _ _ _ _ q3008 q3002 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3010 := Oom.fuse_left _ _ _ _ _ _ q3009 q3001 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3011 := Oom.fuse_cancel _ _ _ _ _ _ q3010 q2984 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3012 := Oom.fuse_both _ _ _ _ _ _ q3011 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3013 := Oom.fuse_cancel _ _ _ _ _ _ q568 q101 (Int.negSucc 19999) (Int.ofNat 20000) rfl
   have q3014 := Oom.fuse_left _ _ _ _ _ _ q3013 q155 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q3015 := Oom.fuse_left _ _ _ _ _ _ q3014 q549 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3016 := Oom.fuse_left _ _ _ _ _ _ q3015 q3002 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3017 := Oom.fuse_cancel _ _ _ _ _ _ q3016 q3001 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3018 := Oom.fuse_both _ _ _ _ _ _ q3017 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3019 := Oom.fuse_cancel _ _ _ _ _ _ q818 q155 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q3020 := Oom.fuse_cancel _ _ _ _ _ _ q3019 q549 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3021 := Oom.fuse_cancel _ _ _ _ _ _ q3020 q3002 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3022 := Oom.fuse_both _ _ _ _ _ _ q3021 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3023 := Oom.eq_le (Focus.hop f) _ (@Eq.refl ℕ (f.b * f.w))
   let q3024 := Oom.L (f.b * f.w)
   have q3025 := Oom.fuse_right _ _ _ _ _ _ q854 q155 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q3026 := Oom.fuse_right _ _ _ _ _ _ q3025 q549 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3027 := Oom.fuse_left _ _ _ _ _ _ q3026 q3024 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3028 := Oom.fuse_cancel _ _ _ _ _ _ q3027 q3002 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3029 := Oom.fuse_both _ _ _ _ _ _ q3028 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q3032 := Oom.dot (Int.negSucc 0) q3024 Oom.dotZ
   have q3033 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (f.b * f.w))
   have q3035 := fun (q3030 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3024 (Oom.dot (Int.ofNat 1) q1153 (Oom.dot (Int.ofNat 1) q945 Oom.dotZ))))) (q3031 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU q3032)) => And.left q3033 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q3024 _ _ _ (@Oom.Order.step _ _ q945 q1153 _ _ rfl) rfl) q3030) q3031
   have q3036 := Oom.fuse_left _ _ _ _ _ _ q3025 q945 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3037 := Oom.fuse_right _ _ _ _ _ _ q3036 q549 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3038 := Oom.fuse_left _ _ _ _ _ _ q3037 q1153 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3039 := Oom.fuse_cancel _ _ _ _ _ _ q3038 q3024 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3040 := Oom.fuse_both _ _ _ _ _ _ q3039 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3041 := Oom.fuse_cancel _ _ _ _ _ _ q568 q155 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q3042 := Oom.fuse_left _ _ _ _ _ _ q3041 q945 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3043 := Oom.fuse_cancel _ _ _ _ _ _ q3042 q549 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3044 := Oom.fuse_cancel _ _ _ _ _ _ q3043 q1153 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3045 := Oom.fuse_both _ _ _ _ _ _ q3044 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3046 := Oom.fuse_pos _ _ _ _ _ _ q3045 rfl rfl rfl true _ q952 (Oom.FM.Forward.toHolds _ _ q1258)
   have q3047 := Oom.fuse_neg _ _ _ _ _ _ q3040 rfl rfl rfl false false q3046
   have q3048 := Oom.fuse_left _ _ _ _ _ _ q1219 (Oom.V q24) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3049 := Oom.fuse_right _ _ _ _ _ _ q3048 q71 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
   have q3050 := Oom.fuse_cancel _ _ _ _ _ _ q3049 q101 (Int.negSucc 103999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3051 := Oom.fuse_both _ _ _ _ _ _ q3050 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3052 := Oom.fuse_left _ _ _ _ _ _ q1223 (Oom.V q24) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3053 := Oom.fuse_right _ _ _ _ _ _ q3052 q40 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) q1224
   have q3054 := Oom.fuse_cancel _ _ _ _ _ _ q3053 q71 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3055 := Oom.fuse_both _ _ _ _ _ _ q3054 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3056 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q3057 := Oom.fuse_left _ _ _ _ _ _ q3056 (Oom.V q24) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3058 := Oom.fuse_cancel _ _ _ _ _ _ q3057 q40 (Int.negSucc 103999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3059 := Oom.fuse_both _ _ _ _ _ _ q3058 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q1230
   have q3060 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q3061 := Oom.fuse_cancel _ _ _ _ _ _ q3060 (Oom.V q24) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3062 := Oom.fuse_both _ _ _ _ _ _ q3061 Oom.dotU (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 0) (Int.negSucc 0) q1230
   have q3063 := Oom.fuse_pos _ _ _ _ _ _ q3062 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2908
   have q3064 := Oom.fuse_pos _ _ _ _ _ _ q3059 rfl rfl rfl true _ q3063 q900
   have q3065 := Oom.fuse_pos _ _ _ _ _ _ q3055 rfl rfl rfl true _ q3064 q905
   have q3066 := Oom.fuse_pos _ _ _ _ _ _ q3051 rfl rfl rfl true _ q3065 q1234
   have q3067 := Oom.fuse_right _ _ _ _ _ _ q2885 q101 (Int.negSucc 999999999999999999) (Int.negSucc 103999999999999999999) rfl
   have q3068 := Oom.fuse_cancel _ _ _ _ _ _ q3067 q155 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q3069 := Oom.fuse_both _ _ _ _ _ _ q3068 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3070 := Oom.fuse_pos _ _ _ _ _ _ q3069 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3066 q1236
   have q3071 := Oom.fuse_left _ _ _ _ _ _ q568 q155 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q3072 := Oom.fuse_cancel _ _ _ _ _ _ q3071 q549 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3073 := Oom.fuse_both _ _ _ _ _ _ q3072 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3074 := Oom.fuse_pos _ _ _ _ _ _ q3073 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3070 q1248
   have q3075 := Oom.fuse_cancel _ _ _ _ _ _ q3026 q3024 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3076 := Oom.fuse_both _ _ _ _ _ _ q3075 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3077 := Oom.fuse_neg _ _ _ _ _ _ q3076 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3074
   have q3078 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q3035 q3047 q3077)
   have q3079 := Oom.fuse_cancel _ _ _ _ _ _ q3020 q3024 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3080 := Oom.fuse_both _ _ _ _ _ _ q3079 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3081 := Oom.fuse_pos _ _ _ _ _ _ q3080 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3078
   have q3082 := Oom.fuse_neg _ _ _ _ _ _ q3029 rfl rfl rfl false false q3081
   have q3083 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3002 (Oom.dot (Int.ofNat 1) q3024 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q3023) q3082
   have q3084 := Oom.fuse_pos _ _ _ _ _ _ q3022 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3083)
   have q3085 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.S ^ shield 20000 :)) _ (shield_eq 20000) (@Eq.refl Bool true)
   have q3086 := Oom.fuse_right _ _ _ _ _ _ q880 q101 (Int.ofNat 20000) (Int.negSucc 0) rfl
   have q3087 := Oom.fuse_left _ _ _ _ _ _ q3086 q1578 (Int.ofNat 20000) (Int.ofNat 1) rfl
   have q3088 := Oom.fuse_cancel _ _ _ _ _ _ q3087 q3001 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3089 := Oom.fuse_both _ _ _ _ _ _ q3088 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3090 := Oom.fuse_neg _ _ _ _ _ _ q3089 rfl rfl rfl false false q1600
   have q3091 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000000000000000000000000000000000000000) (Int.ofNat 1)
   have q3092 := Oom.fuse_right _ _ _ _ _ _ q3091 q40 (Int.negSucc 999999999999999999) (Int.negSucc 19999999999999999999999999999999999999999999999999999999999) rfl
   have q3093 := Oom.fuse_cancel _ _ _ _ _ _ q3092 q71 (Int.negSucc 19999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3094 := Oom.fuse_both _ _ _ _ _ _ q3093 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3095 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000000000000000000000000000000000000000000000000000000000) (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q3096 := Oom.fuse_cancel _ _ _ _ _ _ q3095 q40 (Int.negSucc 19999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3097 := @Eq.refl ℤ (Int.negSucc 20000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q3098 := Oom.fuse_both _ _ _ _ _ _ q3096 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q3097
   have q3099 := Oom.fuse_pos _ _ _ _ _ _ q3098 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q900
   have q3100 := Oom.fuse_pos _ _ _ _ _ _ q3094 rfl rfl rfl true _ q3099 q905
   have q3101 := Oom.fuse_right _ _ _ _ _ _ q896 q71 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 19999999999999999999999999999999999999999) rfl
   have q3102 := Oom.fuse_cancel _ _ _ _ _ _ q3101 q101 (Int.negSucc 19999) (Int.ofNat 1) rfl
   have q3103 := Oom.fuse_both _ _ _ _ _ _ q3102 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3104 := Oom.fuse_pos _ _ _ _ _ _ q3103 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3100 q1234
   have q3105 := Oom.fuse_right _ _ _ _ _ _ q59 q101 (Int.ofNat 20000) (Int.negSucc 19999) rfl
   have q3106 := Oom.fuse_cancel _ _ _ _ _ _ q3105 q3001 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3107 := Oom.fuse_both _ _ _ _ _ _ q3106 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q3108 := Oom.fuse_neg _ _ _ _ _ _ q3107 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3104
   have q3109 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3001 (Oom.dot (Int.ofNat 20000) q1578 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q3001 Oom.dotZ))) _ q3085 q3090 q3108
   have q3110 := Oom.fuse_pos _ _ _ _ _ _ q3018 rfl rfl rfl true _ q3084 (Oom.FM.Forward.toHolds _ _ q3109)
   have q3111 := Oom.fuse_neg _ _ _ _ _ _ q3012 rfl rfl rfl false false q3110
   have q3112 := Oom.fuse_left _ _ _ _ _ _ q568 q101 (Int.negSucc 19999) (Int.negSucc 19999) rfl
   have q3113 := Oom.fuse_left _ _ _ _ _ _ q3112 q155 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q3114 := Oom.fuse_cancel _ _ _ _ _ _ q3113 q549 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3115 := Oom.fuse_both _ _ _ _ _ _ q3114 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3116 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000020000) (Int.ofNat 1)
   have q3117 := Oom.fuse_left _ _ _ _ _ _ q3116 (Oom.V q24) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3118 := Oom.fuse_right _ _ _ _ _ _ q3117 q71 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 104000000000000019999999999999999999999999999999999999999) rfl
   have q3119 := Oom.fuse_cancel _ _ _ _ _ _ q3118 q101 (Int.negSucc 104000000000000019999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3120 := Oom.fuse_both _ _ _ _ _ _ q3119 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q3121 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000020000000000000000000000000000000000000000) (Int.ofNat 1)
   have q3122 := Oom.fuse_left _ _ _ _ _ _ q3121 (Oom.V q24) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3123 := @Eq.refl ℤ (Int.negSucc 104000000000000019999999999999999999999999999999999999999999999999999999999)
   have q3124 := Oom.fuse_right _ _ _ _ _ _ q3122 q40 (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000019999999999999999999999999999999999999999999999999999999999) q3123
   have q3125 := Oom.fuse_cancel _ _ _ _ _ _ q3124 q71 (Int.negSucc 104000000000000019999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3126 := Oom.fuse_both _ _ _ _ _ _ q3125 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q3127 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000020000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q3128 := Oom.fuse_left _ _ _ _ _ _ q3127 (Oom.V q24) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3129 := Oom.fuse_cancel _ _ _ _ _ _ q3128 q40 (Int.negSucc 104000000000000019999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3130 := @Eq.refl ℤ (Int.negSucc 104000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q3131 := Oom.fuse_both _ _ _ _ _ _ q3129 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000) q3130
   have q3132 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000020000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q3133 := Oom.fuse_cancel _ _ _ _ _ _ q3132 (Oom.V q24) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3134 := Oom.fuse_both _ _ _ _ _ _ q3133 Oom.dotU (Int.negSucc 104000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 0) (Int.negSucc 0) q3130
   have q3135 := Oom.fuse_pos _ _ _ _ _ _ q3134 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q2908
   have q3136 := Oom.fuse_pos _ _ _ _ _ _ q3131 rfl rfl rfl true _ q3135 q900
   have q3137 := Oom.fuse_pos _ _ _ _ _ _ q3126 rfl rfl rfl true _ q3136 q905
   have q3138 := Oom.fuse_pos _ _ _ _ _ _ q3120 rfl rfl rfl true _ q3137 q1234
   have q3139 := Oom.fuse_both _ _ _ _ _ _ q2885 q101 (Int.negSucc 19999) (Int.negSucc 999999999999999999) (Int.negSucc 104000000000000019999) rfl
   have q3140 := Oom.fuse_cancel _ _ _ _ _ _ q3139 q155 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q3141 := Oom.fuse_both _ _ _ _ _ _ q3140 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3142 := Oom.fuse_pos _ _ _ _ _ _ q3141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q3138 q1236
   have q3143 := Oom.fuse_pos _ _ _ _ _ _ q3115 rfl rfl rfl true _ q3142 q1248
   have q3144 := Oom.fuse_cancel _ _ _ _ _ _ q3008 q2984 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3145 := Oom.fuse_both _ _ _ _ _ _ q3144 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3146 := Oom.fuse_neg _ _ _ _ _ _ q3145 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3143
   let q3148 := Oom.L q22
   let q3149 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3148 q552)
   have q3155 := Oom.fuse_left _ _ _ _ _ _ q2156 (Oom.L q20) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3156 := Oom.fuse_cancel _ _ _ _ _ _ q3155 q3148 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3157 := Oom.fuse_both _ _ _ _ _ _ q3156 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3159 := Oom.fuse_left _ _ _ _ _ _ q2156 q2984 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3160 := Oom.fuse_cancel _ _ _ _ _ _ q3159 q3148 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3161 := Oom.fuse_both _ _ _ _ _ _ q3160 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3165 := fun (q3147 : Oom.Miss true q3149 → False) (q3150 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3148 (Oom.dot (Int.ofNat 1) (Oom.L q20) Oom.dotZ))) → Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q3148 (Oom.dot (Int.ofNat 1) q2984 Oom.dotZ))) → False) (q3151 : Oom.Miss true q2965) (q3152 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q2984 q552))) =>
     have q3163 := (fun (q3154 : Oom.Holds true q3149) => have q3158 := (Oom.fuse_pos _ _ _ _ _ _ q3157 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3151 q3154 :); have q3162 := (Oom.fuse_pos _ _ _ _ _ _ q3161
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3152 q3154 :); (q3150 q3158 q3162 :) :); (Oom.pivot _ _ (fun (q3153 : Oom.Miss true q3149) => q3147 q3153) q3163 :)
   let q3167 := Oom.L q2
   have q3170 := Oom.fuse_right _ _ _ _ _ _ q59 (Oom.V q24) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3171 := Oom.fuse_right _ _ _ _ _ _ q3170 q101 (Int.negSucc 49999) (Int.ofNat 50000) rfl
   have q3172 := Oom.fuse_right _ _ _ _ _ _ q3171 q155 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q3173 := Oom.fuse_right _ _ _ _ _ _ q3172 q549 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3174 := Oom.fuse_left _ _ _ _ _ _ q3173 q3167 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3175 := Oom.fuse_cancel _ _ _ _ _ _ q3174 q3148 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3176 := Oom.fuse_both _ _ _ _ _ _ q3175 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3177 := Oom.fuse_cancel _ _ _ _ _ _ q65 (Oom.V q24) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3178 := Oom.fuse_cancel _ _ _ _ _ _ q3177 q101 (Int.ofNat 50000) (Int.negSucc 49999) rfl
   have q3179 := Oom.fuse_cancel _ _ _ _ _ _ q3178 q155 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q3180 := Oom.fuse_cancel _ _ _ _ _ _ q3179 q549 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3181 := Oom.fuse_cancel _ _ _ _ _ _ q3180 q3167 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3182 := Oom.fuse_both _ _ _ _ _ _ q3181 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q3184 := Oom.L (c.S ^ shield 50000)
   have q3188 := fun (q3183 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3167 (Oom.dot (Int.negSucc 0) q3184 (Oom.dot (Int.negSucc 0) q3002 Oom.dotZ))))) (q3185 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q3002 Oom.dotZ))) (q3186 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q3184 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q3167 _ _ _
     (@Oom.Order.step _ _ q3002 q3184 _ _ rfl) rfl) q3183) q3185 q3186
   have q3189 := Oom.fuse_left _ _ _ _ _ _ q3173 q3002 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3190 := Oom.fuse_left _ _ _ _ _ _ q3189 q3184 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3191 := Oom.fuse_cancel _ _ _ _ _ _ q3190 q3167 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3192 := Oom.fuse_both _ _ _ _ _ _ q3191 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3193 := Oom.fuse_cancel _ _ _ _ _ _ q221 q101 (Int.ofNat 50000) (Int.negSucc 49999) rfl
   have q3194 := Oom.fuse_left _ _ _ _ _ _ q3193 q155 (Int.ofNat 104) (Int.ofNat 104) rfl
   have q3195 := Oom.fuse_left _ _ _ _ _ _ q3194 q549 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3196 := Oom.fuse_left _ _ _ _ _ _ q3195 q3002 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3197 := Oom.fuse_cancel _ _ _ _ _ _ q3196 q3184 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3198 := Oom.fuse_both _ _ _ _ _ _ q3197 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3199 := Oom.fuse_cancel _ _ _ _ _ _ q3177 q155 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q3200 := Oom.fuse_cancel _ _ _ _ _ _ q3199 q549 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3201 := Oom.fuse_cancel _ _ _ _ _ _ q3200 q3002 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3202 := Oom.fuse_both _ _ _ _ _ _ q3201 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3204 := Oom.eq_le _ (Focus.hop f) (@Eq.refl ℕ (f.b * f.w))
   have q3206 := fun (q3203 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3002 q3032))) => Oom.Laws.L_leRow _ _ q3204 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q3024 q3002 _ q3032 rfl) q3203)
   have q3207 := Oom.fuse_right _ _ _ _ _ _ q3170 q155 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q3208 := Oom.fuse_right _ _ _ _ _ _ q3207 q549 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3209 := Oom.fuse_left _ _ _ _ _ _ q3208 q3024 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3210 := Oom.fuse_cancel _ _ _ _ _ _ q3209 q3002 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3211 := Oom.fuse_both _ _ _ _ _ _ q3210 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3216 := fun (q3212 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3024 (Oom.dot (Int.negSucc 0) q1153 (Oom.dot (Int.negSucc 0) q945 Oom.dotZ))))) (q3213 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q945 Oom.dotZ))) (q3214 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1153 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q3024 _ _ _
     (@Oom.Order.step _ _ q945 q1153 _ _ rfl) rfl) q3212) q3213 q3214
   have q3217 := Oom.fuse_left _ _ _ _ _ _ q3207 q945 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3218 := Oom.fuse_right _ _ _ _ _ _ q3217 q549 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q3219 := Oom.fuse_left _ _ _ _ _ _ q3218 q1153 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3220 := Oom.fuse_cancel _ _ _ _ _ _ q3219 q3024 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3221 := Oom.fuse_both _ _ _ _ _ _ q3220 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3222 := Oom.fuse_cancel _ _ _ _ _ _ q221 q155 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q3223 := Oom.fuse_left _ _ _ _ _ _ q3222 q945 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3224 := Oom.fuse_cancel _ _ _ _ _ _ q3223 q549 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3225 := Oom.fuse_cancel _ _ _ _ _ _ q3224 q1153 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3226 := Oom.fuse_both _ _ _ _ _ _ q3225 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3229 := fun (q3227 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q945 (Oom.dot (Int.negSucc 0) q932 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.b_eq c f)))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q932 q945 _ _ rfl) q3227)
   have q3230 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ f.d :))
   have q3232 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.binary c f))
   have q3234 := fun (q3231 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V f.d) q28))) => Oom.Laws.V_le _ _ q3232 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ q28 rfl) q3231)
   have q3235 := Oom.fuse_cancel _ _ _ _ _ _ q3177 (Oom.V f.d) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3236 := Oom.fuse_both _ _ _ _ _ _ q3235 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3237 := Oom.fuse_pos _ _ _ _ _ _ q3236 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3234)
   have q3238 := Oom.fuse_left _ _ _ _ _ _ q3170 (Oom.V f.d) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3239 := Oom.fuse_cancel _ _ _ _ _ _ q3238 q932 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3240 := Oom.fuse_both _ _ _ _ _ _ q3239 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3241 := Oom.fuse_neg _ _ _ _ _ _ q3240 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3237
   have q3242 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q932 (Oom.dot (Int.negSucc 0) (Oom.V f.d) Oom.dotZ)))) _ q3230 q3241
   have q3243 := Oom.fuse_cancel _ _ _ _ _ _ q3177 q932 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3244 := Oom.fuse_both _ _ _ _ _ _ q3243 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3245 := Oom.fuse_pos _ _ _ _ _ _ q3244 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3242)
   have q3246 := Oom.fuse_left _ _ _ _ _ _ q3170 q932 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3247 := Oom.fuse_cancel _ _ _ _ _ _ q3246 q945 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3248 := Oom.fuse_both _ _ _ _ _ _ q3247 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3249 := Oom.fuse_neg _ _ _ _ _ _ q3248 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q3245
   have q3250 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q3229 q3249)
   have q3251 := Oom.fuse_cancel _ _ _ _ _ _ q3177 q945 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3252 := Oom.fuse_both _ _ _ _ _ _ q3251 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3253 := Oom.fuse_pos _ _ _ _ _ _ q3252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3250
   have q3256 := fun (q3254 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1153 q1181))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.w_eq c f))) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q1174 q1153 _ q1181 rfl) q3254)
   have q3257 := Oom.fuse_right _ _ _ _ _ _ q59 q155 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q3258 := Oom.fuse_right _ _ _ _ _ _ q3257 q549 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3259 := Oom.fuse_left _ _ _ _ _ _ q3258 q1174 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3260 := Oom.fuse_cancel _ _ _ _ _ _ q3259 q1153 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3261 := Oom.fuse_both _ _ _ _ _ _ q3260 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3262 := Oom.fuse_cancel _ _ _ _ _ _ q65 q155 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q3263 := Oom.fuse_cancel _ _ _ _ _ _ q3262 q549 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3264 := Oom.fuse_cancel _ _ _ _ _ _ q3263 q1174 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3265 := Oom.fuse_both _ _ _ _ _ _ q3264 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3270 := fun (q3266 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1174 (Oom.dot (Int.negSucc 0) q1179 (Oom.dot (Int.negSucc 0) q628 Oom.dotZ))))) (q3267 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q628 Oom.dotZ))) (q3268 : Oom.Miss false q1241) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1174 _ _ _ (@Oom.Order.step _ _ q628 q1179 _ _ rfl) rfl) q3266) q3267 q3268
   have q3271 := Oom.fuse_left _ _ _ _ _ _ q3258 q628 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3272 := Oom.fuse_left _ _ _ _ _ _ q3271 q1179 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3273 := Oom.fuse_cancel _ _ _ _ _ _ q3272 q1174 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3274 := Oom.fuse_both _ _ _ _ _ _ q3273 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3275 := Oom.fuse_left _ _ _ _ _ _ q3262 q549 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3276 := Oom.fuse_left _ _ _ _ _ _ q3275 q628 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3277 := Oom.fuse_cancel _ _ _ _ _ _ q3276 q1179 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3278 := Oom.fuse_both _ _ _ _ _ _ q3277 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3281 := fun (q3279 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q628 (Oom.dot (Int.negSucc 0) (Oom.L q24) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q3232 (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ q628 _ _ rfl) q3279)
   have q3282 := Oom.fuse_right _ _ _ _ _ _ q59 q549 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3283 := Oom.fuse_left _ _ _ _ _ _ q3282 (Oom.L q24) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3284 := Oom.fuse_cancel _ _ _ _ _ _ q3283 q628 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3285 := Oom.fuse_both _ _ _ _ _ _ q3284 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3286 := Oom.fuse_cancel _ _ _ _ _ _ q65 q549 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3287 := Oom.fuse_cancel _ _ _ _ _ _ q3286 (Oom.L q24) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3288 := Oom.fuse_both _ _ _ _ _ _ q3287 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3289 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q24) (Oom.dot (Int.negSucc 0) q549 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q24))
   have q3290 := Oom.fuse_pos _ _ _ _ _ _ q3288 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3289
   have q3291 := Oom.fuse_neg _ _ _ _ _ _ q3285 rfl rfl rfl false false q3290
   have q3292 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q3281 q3291)
   have q3293 := Oom.fuse_cancel _ _ _ _ _ _ q3286 q628 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3294 := Oom.fuse_both _ _ _ _ _ _ q3293 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3295 := Oom.fuse_pos _ _ _ _ _ _ q3294 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3292
   have q3296 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ q1172) _ (shield_eq 104) (@Eq.refl Bool true)
   have q3297 := Oom.fuse_right _ _ _ _ _ _ q1193 q155 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q3298 := Oom.fuse_left _ _ _ _ _ _ q3297 q598 (Int.negSucc 103) (Int.negSucc 0) rfl
   have q3299 := Oom.fuse_cancel _ _ _ _ _ _ q3298 q1179 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3300 := Oom.fuse_both _ _ _ _ _ _ q3299 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3301 := Oom.fuse_neg _ _ _ _ _ _ q3300 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ q599 _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q620 q598 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ q599 (Oom.FM.Forward.lift1 _ _ q615 q626)))
   have q3302 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1179 (Oom.dot (Int.negSucc 103) q598 Oom.dotZ)))) _ q3296 q3301
   have q3303 := Oom.fuse_pos _ _ _ _ _ _ q3278 rfl rfl rfl true _ q3295 (Oom.FM.Forward.toHolds _ _ q3302)
   have q3304 := Oom.fuse_neg _ _ _ _ _ _ q3274 rfl rfl rfl false false q3303
   have q3305 := Oom.fuse_right _ _ _ _ _ _ q65 q549 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3306 := Oom.fuse_cancel _ _ _ _ _ _ q3305 q628 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3307 := Oom.fuse_both _ _ _ _ _ _ q3306 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q3308 := Oom.fuse_both _ _ _ _ _ _ q650 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q3309 := Oom.fuse_pos _ _ _ _ _ _ q3308 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1248
   have q3310 := Oom.fuse_pos _ _ _ _ _ _ q3307 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3309 q3292
   let q3311 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1174 (Oom.dot (Int.negSucc 0) q549 (Oom.dot (Int.negSucc 103) q155 Oom.dotZ)))
   have q3312 := Oom.FM.Forward.constImp (Oom.Miss false q3311) _ q3310
   have q3313 := Oom.fuse_pos _ _ _ _ _ _ q1231 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q900
   have q3314 := Oom.fuse_pos _ _ _ _ _ _ q1227 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3313 q905
   have q3315 := Oom.fuse_pos _ _ _ _ _ _ q1222 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3314 q1234
   have q3316 := Oom.fuse_pos _ _ _ _ _ _ q1218 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3315 q1236
   have q3317 := Oom.fuse_right _ _ _ _ _ _ q65 q155 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q3318 := Oom.fuse_cancel _ _ _ _ _ _ q3317 q1179 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3319 := Oom.fuse_both _ _ _ _ _ _ q3318 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q3320 := Oom.fuse_pos _ _ _ _ _ _ q3319 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3316 (Oom.FM.Forward.toHolds _ _ q3302)
   have q3321 := Oom.FM.Forward.constImp (Oom.Miss false q3311) _ q3320
   have q3322 := Oom.FM.Forward.lift3 _ _ _ _ q3270 q3304 q3312 q3321
   have q3323 := Oom.fuse_pos _ _ _ _ _ _ q3265 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3322)
   have q3324 := Oom.fuse_neg _ _ _ _ _ _ q3261 rfl rfl rfl false false q3323
   have q3325 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q3256 q3324)
   have q3326 := Oom.fuse_pos _ _ _ _ _ _ q3226 rfl rfl rfl true _ q3253 q3325
   have q3327 := Oom.fuse_neg _ _ _ _ _ _ q3221 rfl rfl rfl false false q3326
   let q3328 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3024 (Oom.dot (Int.negSucc 0) q549 (Oom.dot (Int.negSucc 103) q155 q28)))
   have q3329 := Oom.fuse_cancel _ _ _ _ _ _ q2153 q945 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3330 := Oom.fuse_both _ _ _ _ _ _ q3329 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q3331 := Oom.fuse_both _ _ _ _ _ _ q818 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q3332 := Oom.fuse_pos _ _ _ _ _ _ q3331 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q2908
   have q3333 := Oom.fuse_pos _ _ _ _ _ _ q3330 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3332 q3250
   have q3334 := Oom.FM.Forward.constImp (Oom.Miss false q3328) _ q3333
   have q3335 := Oom.fuse_right _ _ _ _ _ _ q3317 q549 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3336 := Oom.fuse_cancel _ _ _ _ _ _ q3335 q1153 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3337 := Oom.fuse_both _ _ _ _ _ _ q3336 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3338 := Oom.fuse_pos _ _ _ _ _ _ q1247 rfl rfl rfl false _ q3316 q1248
   have q3339 := Oom.fuse_pos _ _ _ _ _ _ q3337 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3338 q3325
   have q3340 := Oom.FM.Forward.constImp (Oom.Miss false q3328) _ q3339
   have q3341 := Oom.FM.Forward.lift3 _ _ _ _ q3216 q3327 q3334 q3340
   have q3342 := Oom.fuse_cancel _ _ _ _ _ _ q3200 q3024 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3343 := Oom.fuse_both _ _ _ _ _ _ q3342 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3344 := Oom.fuse_pos _ _ _ _ _ _ q3343 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3341)
   have q3345 := Oom.fuse_neg _ _ _ _ _ _ q3211 rfl rfl rfl false false q3344
   have q3346 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q3206 q3345)
   have q3347 := Oom.fuse_pos _ _ _ _ _ _ q3202 rfl rfl rfl true _ Oom.miss_zero q3346
   have q3348 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.S ^ shield 50000 :)) _ (shield_eq 50000) (@Eq.refl Bool true)
   have q3349 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 50000)
   have q3350 := Oom.fuse_right _ _ _ _ _ _ q3349 q101 (Int.negSucc 49999) (Int.ofNat 1) rfl
   have q3351 := Oom.fuse_left _ _ _ _ _ _ q3350 q1578 (Int.negSucc 49999) (Int.negSucc 0) rfl
   have q3352 := Oom.fuse_cancel _ _ _ _ _ _ q3351 q3184 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3353 := Oom.fuse_both _ _ _ _ _ _ q3352 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3356 := fun (q3354 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1578 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dS)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.S_eq c)))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q1578 _ _ rfl) q3354)
   have q3357 := Oom.fuse_right _ _ _ _ _ _ q59 q101 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3358 := Oom.fuse_left _ _ _ _ _ _ q3357 (Oom.L (2 ^ c.dS) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3359 := Oom.fuse_cancel _ _ _ _ _ _ q3358 q1578 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q3360 := Oom.fuse_both _ _ _ _ _ _ q3359 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q3361 := Oom.fuse_cancel _ _ _ _ _ _ q65 q101 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q3362 := Oom.fuse_cancel _ _ _ _ _ _ q3361 (Oom.L (2 ^ c.dS) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3363 := Oom.fuse_both _ _ _ _ _ _ q3362 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3364 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dS :))
   have q3365 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dS)) (Oom.dot (Int.negSucc 0) q101 Oom.dotZ)) :) q3364
   have q3366 := Oom.fuse_pos _ _ _ _ _ _ q3363 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3365
   have q3367 := Oom.fuse_neg _ _ _ _ _ _ q3360 rfl rfl rfl false false q3366
   have q3368 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q3356 q3367)
   have q3369 := Oom.fuse_cancel _ _ _ _ _ _ q3361 q1578 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3370 := Oom.fuse_both _ _ _ _ _ _ q3369 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q3371 := Oom.fuse_pos _ _ _ _ _ _ q3370 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q3368
   have q3372 := Oom.fuse_neg _ _ _ _ _ _ q3353 rfl rfl rfl false false q3371
   have q3373 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3184 (Oom.dot (Int.negSucc 49999) q1578 Oom.dotZ)))) _ q3348 q3372
   have q3374 := Oom.fuse_pos _ _ _ _ _ _ q3198 rfl rfl rfl true _ q3347 (Oom.FM.Forward.toHolds _ _ q3373)
   have q3375 := Oom.fuse_neg _ _ _ _ _ _ q3192 rfl rfl rfl false false q3374
   have q3376 := Oom.fuse_right _ _ _ _ _ _ q2153 q155 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q3377 := Oom.fuse_right _ _ _ _ _ _ q3376 q549 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q3378 := Oom.fuse_cancel _ _ _ _ _ _ q3377 q3002 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3379 := Oom.fuse_both _ _ _ _ _ _ q3378 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3380 := Oom.fuse_pos _ _ _ _ _ _ q3062 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q2908
   have q3381 := Oom.fuse_pos _ _ _ _ _ _ q3059 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3380 q900
   have q3382 := Oom.fuse_pos _ _ _ _ _ _ q3055 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3381 q905
   have q3383 := Oom.fuse_pos _ _ _ _ _ _ q3051 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3382 q1234
   have q3384 := Oom.fuse_pos _ _ _ _ _ _ q3069 rfl rfl rfl false _ q3383 q1236
   have q3385 := Oom.fuse_pos _ _ _ _ _ _ q3073 rfl rfl rfl false _ q3384 q1248
   have q3386 := Oom.fuse_pos _ _ _ _ _ _ q3379 rfl rfl rfl false _ q3385 q3346
   let q3387 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3167 q552)
   have q3388 := Oom.FM.Forward.constImp (Oom.Miss false q3387) _ q3386
   have q3389 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000) (Int.ofNat 1)
   have q3390 := Oom.fuse_right _ _ _ _ _ _ q3389 q71 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 49999999999999999999999999999999999999999) rfl
   have q3391 := Oom.fuse_cancel _ _ _ _ _ _ q3390 q101 (Int.negSucc 49999) (Int.ofNat 1) rfl
   have q3392 := Oom.fuse_both _ _ _ _ _ _ q3391 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3393 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000000000) (Int.ofNat 1)
   have q3394 := Oom.fuse_right _ _ _ _ _ _ q3393 q40 (Int.negSucc 999999999999999999) (Int.negSucc 49999999999999999999999999999999999999999999999999999999999) rfl
   have q3395 := Oom.fuse_cancel _ _ _ _ _ _ q3394 q71 (Int.negSucc 49999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3396 := Oom.fuse_both _ _ _ _ _ _ q3395 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q3397 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000000000000000000000000000) (Int.ofNat 50000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q3398 := Oom.fuse_cancel _ _ _ _ _ _ q3397 q40 (Int.negSucc 49999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q3399 := @Eq.refl ℤ (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q3400 := Oom.fuse_both _ _ _ _ _ _ q3398 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q3399
   have q3401 := Oom.fuse_pos _ _ _ _ _ _ q3400 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q900
   have q3402 := Oom.fuse_pos _ _ _ _ _ _ q3396 rfl rfl rfl false _ q3401 q905
   have q3403 := Oom.fuse_pos _ _ _ _ _ _ q3392 rfl rfl rfl false _ q3402 q1234
   have q3404 := Oom.fuse_right _ _ _ _ _ _ q65 q101 (Int.negSucc 49999) (Int.negSucc 49999) rfl
   have q3405 := Oom.fuse_cancel _ _ _ _ _ _ q3404 q3184 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q3406 := Oom.fuse_both _ _ _ _ _ _ q3405 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q3407 := Oom.fuse_pos _ _ _ _ _ _ q3406 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q3403 (Oom.FM.Forward.toHolds _ _ q3373)
   have q3408 := Oom.FM.Forward.constImp (Oom.Miss false q3387) _ q3407
   have q3409 := Oom.FM.Forward.lift3 _ _ _ _ q3188 q3375 q3388 q3408
   have q3410 := Oom.fuse_pos _ _ _ _ _ _ q3182 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q3409)
   have q3411 := Oom.fuse_neg _ _ _ _ _ _ q3176 rfl rfl rfl true true q3410
   have q3412 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q22))
   have q3415 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q20))
   have q3420 := fun (q3417 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2682 (Oom.dot (Int.ofNat 1) q2649 q2685)))) (q3418 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q2682 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q794 q2648 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2682 _ _ _ (@Oom.Order.step _ _ q795 q2649 _ q2685 rfl) rfl) q3417) q3418
   have q3427 := fun (q3424 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2605 (Oom.dot (Int.ofNat 1) q2580 (Oom.dot (Int.ofNat 1) (Oom.L 16) Oom.dotZ))))) (q3425 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2605 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q2604)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2605 _ _ _
     (@Oom.Order.step _ _ _ q2580 _ _ rfl) rfl) q3424) q3425
   have q3430 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q2511 + 1)))
   have q3433 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q2431 + 1)))
   have q3436 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 f.w + Nat.clog 2 q3))
   have q3442 := fun (q3439 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2170 (Oom.dot (Int.ofNat 1) q2136 (Oom.dot (Int.ofNat 1) q985 Oom.dotZ))))) (q3440 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q2170 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q10)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2170 _ _ _ (@Oom.Order.step _ _ q985 q2136 _ _ rfl) rfl) q3439) q3440
   have q3443 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q9))
   have q3446 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 f.w + q1892))
   have q3460 := fun (q1 : Nat.lt q2 q22) => have q3169 := (fun (q3166 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3148 (Oom.dot (Int.negSucc 0) q3167 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q3167 q3148 _ _ rfl) q3166) :); have q3413 := (Oom.combine _ _ _ q3165 (Oom.FM.Forward.lift1 _ _ q3169 q3411) q3412 :); have q3414 := (Oom.combine _ _ _ q2999
     (Oom.FM.Forward.lift2 _ _ _ q3005 q3111 q3146) q3413 :); have q3416 := (Oom.combine _ _ _ q2748 q2963 (Oom.combine _ _ _ q2982 q3414 q3415) :); have q3421 := (Oom.combine _ _ _ q2700 (Oom.combine _ _ _ q2717 q2729 q3416) q3420 :);
     have q3422 := (Oom.combine _ _ _ q2664 (Oom.Laws.L_leRow _ _ (peak_le q2680)) q3421 :); have q3423 := (Oom.combine _ _ _ q2646 q3422 (And.left (@Oom.Laws.L_add_up q12 q2604 _ rfl)) :); have q3428 := (Oom.combine _ _ _ q2602
     (Oom.combine _ _ _ q2624 q3423 q3427) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q2579)) :); have q3429 := (Oom.combine _ _ _ q2577 (@Oom.Laws.L_leRow q2558 _ (@Oom.C.add q6 _)) q3428 :); have q3431 := (Oom.combine _ _ _ q2534
     (Oom.combine _ _ _ q2556 q3429 q3430) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q2511)) :); have q3432 := (Oom.combine _ _ _ q2509 (@Oom.Laws.L_leRow q2486 _ (@Oom.C.add _ _)) q3431 :); have q3434 := (Oom.combine _ _ _ q2456
     (Oom.combine _ _ _ q2484 q3432 q3433) (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ q2431)) :); have q3435 := (Oom.combine _ _ _ q2403 (@Oom.Laws.L_leRow q2380 _ (@Oom.C.mul _ q3)) (Oom.combine _ _ _ q2421 q2429 q3434) :);
     have q3437 := (Oom.combine _ _ _ q2308 q2348 (Oom.combine _ _ _ q2378 q3435 (And.left q3436)) :); have q3438 := (Oom.combine _ _ _ q2221 q2240 (Oom.combine _ _ _ q2281 q2282 q3437) :); have q3444 := (Oom.combine _ _ _ q2168
     (Oom.combine _ _ _ q2196 q3438 q3442) q3443 :); have q3445 := (Oom.combine _ _ _ q2090 (And.left q2091) (Oom.combine _ _ _ q2121 q2134 q3444) :); have q3447 := (Oom.combine _ _ _ q2015 (Oom.combine _ _ _ q2042 q2062 q3445)
     (And.left q3446) :); have q3448 := (Oom.combine _ _ _ q1878 q1890 (Oom.combine _ _ _ q1914 q1982 q3447) :); have q3449 := (Oom.combine _ _ _ q1749 q1809 (Oom.combine _ _ _ q1843 (And.left q1844) q3448) :);
     have q3450 := (Oom.combine _ _ _ q1555 q1691 (Oom.combine _ _ _ q1719 q1720 q3449) :); have q3451 := (Oom.combine _ _ _ q1411 q1412 (Oom.combine _ _ _ q1443 q1527 q3450) :); have q3452 := (Oom.combine _ _ _ q1021
     (Oom.FM.Forward.lift2 _ _ _ q1026 q1362 q1378) q3451 :); have q3453 := (Oom.combine _ _ _ q779 q792 (Oom.combine _ _ _ q853 q983 q3452) :); have q3454 := (Oom.combine _ _ _ q732 (Oom.FM.Forward.lift1 _ _ q735 q744) q3453 :);
     have q3455 := (Oom.combine _ _ _ q596 q657 (Oom.combine _ _ _ q691 q703 q3454) :); have q3456 := (Oom.combine _ _ _ q547 (Oom.FM.Forward.lift1 _ _ q173 q183) q3455 :); have q3457 := (Oom.combine _ _ _ q503
     (Oom.FM.Forward.lift1 _ _ q120 q153) q3456 :); have q3458 := (Oom.combine _ _ _ q432 (Oom.FM.Forward.lift1 _ _ q89 q99) q3457 :); have q3459 := (Oom.combine _ _ _ q365 (Oom.FM.Forward.lift1 _ _ q58 q69) q3458 :);
     (Oom.combine _ _ _ q38 q310 q3459 :)
   exact Nat.le_of_not_gt q3460)

omit [PairAPI] in
lemma pop_bundle (S : g.Bundle f) :
    f.w * pop (g.activeBundle f S) ≤ (∑ i, pop (S i).1) + f.hop := by
  rw [pop_eq, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  calc
    _ ≤ ∑ i, (pop (S i).1 + f.w) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [activeBundle, pop_eq] using pop_active (count c) (pop (S i).1) f.w
    _ = _ := by simp [Focus.hop, Slot, Finset.sum_add_distrib]

lemma uses_courier (tag) (S R : g.Bundle f) (a) :
    f.hop * uses (g.courier f tag S R a) ≤ 3 * f.hop + ∑ i, pop (S i).1 := by
  have sp := uses_sparse f (g.activeBundle f S) tag (g.words f S) (g.words f R) a
  have pop := g.pop_bundle f S
  unfold courier Focus.hop at *
  linear_combination f.w * sp + pop

variable (tag : Perm f) (S R : g.Bundle f)

def guide : Map f := destination f (g.activeBundle f S) tag

/-- Transport agrees on live bits; packing-address witness is forced.
Masks agree by assumption; tag maps receiving slot to sending slot. -/
lemma pass_courier (masks : ∀ i, (S (tag i)).1 = (R i).1) (a) :
    Pass (g.courier f tag S R a) ↔
      a = g.guide f tag S ∧ ∀ i, g.Agree f (S (tag i)) (R i) := by
  rw [courier, pass_sparse]
  · apply and_congr Iff.rfl
    rw [Prod.forall, forall_comm]
    apply forall_congr'
    intro i
    exact g.chunks_eq f _ _ (masks i)
  · rintro ⟨j, i⟩ h
    change g.chunks f (S (tag i)) j = g.chunks f (R i) j
    rw [g.chunks_off f (S (tag i)) j h, g.chunks_off]
    rw [← masks]
    exact h

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Data
