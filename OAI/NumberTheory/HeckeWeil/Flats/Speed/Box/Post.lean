-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Letters

/-!
# Variable-volume data transport, part I: posting with known addresses

b slots at both ends, and chunks indexed by batch and slot.
Chunks move according to a permutation. Only some batches need
transmitting. The receiver can group by batch inexpensively since the
number of batches is structural.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp
open scoped Classical

namespace Mail

def count (c : Scale) := c.r0 ^ ⌜20000⌝
abbrev Batch (c : Scale) := Fin (count c)

variable {c : Scale} (f : Focus c)

abbrev Address := Batch c × Slot f
abbrev Map := Address f → Address f
abbrev Words := Address f → Bits f.w

variable [PairAPI]

/-- The witness map `a` sends a receiving chunk to its desired sending chunk.
Gather them by sender batch. Within each batch emit a reversed Tag
call: tag from the gathered sender address, checking the gathered receive
words against the send words. -/
def post (a : Map f) (S R : Words f) (live : Batch c → Prop) :
    Batch c → Query f.b f.w :=
  let slots := gatherColor Prod.fst (fun p => (a p).1) (fun p => (a p).2)
  let words := gatherColor Prod.fst (fun p => (a p).1) R
  fun j =>
    if live j then
      some ⟨fun i => slots (j, i), fun i => words (j, i), fun i => S (j, i)⟩
    else none

lemma post_gates :
    Gates (fun p : _ × _ × _ × _ => post f p.1 p.2.1 p.2.2.1 p.2.2.2)
      (f.hop * c.S ^ ⌜10000⌝) := by
  unfold post
  (suffices q0 : OfNat.ofNat (nat_lit 0) + ((tally fun (i : Batch c × Slot f) => OfNat.ofNat (nat_lit 0)) + tally fun (i : Batch c × Slot f) => OfNat.ofNat (nat_lit 0)) + pairCost (Batch c × Slot f) (Batch c) (Slot f) + (OfNat.ofNat
     (nat_lit 0) + ((tally fun (i : Batch c × Slot f) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0)) + pairCost (Batch c × Slot f) (Batch c) (Bits f.w) + tally fun (i : Batch c) => OfNat.ofNat (nat_lit 0) + ((tally fun
     (i : Fin f.b) => OfNat.ofNat (nat_lit 0)) + ((tally fun (i : Fin f.b) => OfNat.ofNat (nat_lit 0)) + tally fun (i : Fin f.b) => OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
     (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * width (Query f.b f.w)) ≤ Focus.hop f * c.S ^ shield (OfNat.ofNat (nat_lit 10000)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q1 := @Finite.of_fintype (Batch c) (Fin.fintype (count c))
      have q2 := @Finite.instProd _ _ q1 (@Finite.of_fintype (Slot f) (Fin.fintype f.b))
      have q4 := @Cost.own (Map f × Words f × Words f × (Batch c → Prop)) instBusProd
      have q6 := fun (q3 : Batch c × Slot f) => have q5 := (Cost.eval (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q4) q3 :); (Cost.fst q5 :)
      have q9 := fun (q7 : Batch c × Slot f) => Cost.snd (@Cost.eval _ _ _ _ _ _ _ (@Cost.fst _ _ _ _ _ _ _ (fun s => s) q4) q7)
      have q10 := Cost.pair (@Cost.lam _ _ _ q2 _ _ _ _ q6) (@Cost.lam _ _ _ q2 _ _ _ _ q9)
      have q11 := @Cost.const (Map f × Words f × Words f × (Batch c → Prop)) (Batch c × Slot f → Batch c) instBusForall (Deck.own (Map f × Words f × Words f × (Batch c → Prop))) Prod.fst
      have q12 := @gatherColor_gates _ _ _ q2 qi1 _ (@instFinitePinFin f.b) _ (@instFinitePinFin (count c))
      have q14 := @instFinitePinFin (count c)
      have q15 := @Cost.weaken _ _ _ (Batch c × Slot f → Slot f) _ instBusForall _ (fun s => s) q4 (fun s => gatherColor Prod.fst (fun p => (s.1 p).1) fun p => (s.1 p).2)
      have q16 := fun (q13 : Batch c × Slot f) => Cost.fst (Cost.eval (Cost.fst q15) q13)
      have q17 := Cost.pair (@Cost.lam _ _ _ q2 _ _ _ _ q16) (@Cost.fst _ _ _ _ _ _ _ _ (@Cost.snd _ _ _ _ _ _ _ _ (@Cost.snd _ _ _ _ _ _ _ _ q15)))
      have q18 := @Cost.const (Map f × Words f × Words f × (Batch c → Prop)) (Batch c × Slot f → Batch c) instBusForall (Deck.add (Deck.own (Map f × Words f × Words f × (Batch c → Prop))) fun s => gatherColor Prod.fst (fun p => (s.1 p).1)
        fun p => (s.1 p).2) Prod.fst
      have q20 := @instFinitePinForall _ _ _ (@Finite.of_fintype (Fin f.w) (Fin.fintype f.w)) (fun (q19 : Fin f.w) => instFinitePinBool)
      have q21 := Cost.map (Cost.pair q18 q17) (@gatherColor_gates _ _ _ q2 qi1 _ q20 _ q14)
      have q23 := @Cost.weaken _ _ _ (Batch c × Slot f → Bits f.w) _ instBusForall _ _ q15 (fun s => gatherColor Prod.fst (fun p => (s.1 p).1) s.2.2.1)
      have q26 := @Cost.last (Map f × Words f × Words f × (Batch c → Prop)) (Batch c × Slot f → Slot f) instBusForall (Deck.own (Map f × Words f × Words f × (Batch c → Prop))) (fun s => gatherColor Prod.fst (fun p => (s.1 p).1) fun p =>
        (s.1 p).2)
      have q27 := @Cost.weaken _ _ _ (Batch c × Slot f → Bits f.w) _ instBusForall _ _ q26 (fun s => gatherColor Prod.fst (fun p => (s.1 p).1) s.2.2.1)
      have q30 := @Cost.last (Map f × Words f × Words f × (Batch c → Prop)) (Batch c × Slot f → Bits f.w) instBusForall (Deck.add (Deck.own (Map f × Words f × Words f × (Batch c → Prop))) fun s => gatherColor Prod.fst (fun p => (s.1 p).1)
        fun p => (s.1 p).2) (fun s => gatherColor Prod.fst (fun p => (s.1 p).1) s.2.2.1)
      have q38 := @Cost.const (Map f × Words f × Words f × (Batch c → Prop)) (Query f.b f.w) instBusOption (Deck.add (Deck.add (Deck.own (Map f × Words f × Words f × (Batch c → Prop))) fun s => gatherColor Prod.fst (fun p => (s.1 p).1)
        fun p => (s.1 p).2) fun s => gatherColor Prod.fst (fun p => (s.1 p).1) s.2.2.1) none
      have q40 := fun (q22 : Batch c) => have q24 := (Cost.eval (Cost.snd (Cost.snd (Cost.snd q23))) q22 :); have q28 := (@Cost.lam _ _ _ (@Finite.of_fintype (Fin f.b) (Fin.fintype f.b)) _ _ _ _ (fun (q25 : Fin f.b) => Cost.eval q27
        (q22, q25)) :); have q31 := (@Cost.lam _ _ _ (@Finite.of_fintype (Fin f.b) (Fin.fintype f.b)) _ _ _ _ (fun (q29 : Fin f.b) => Cost.eval q30 (q22, q29)) :); have q34 := (fun (q32 : Fin f.b) => Cost.eval (@Cost.fst _ _ _ _ _ _ _ _
        (Cost.snd q23)) (q22, q32) :); have q35 := (@Cost.lam _ _ _ (@Finite.of_fintype (Fin f.b) (Fin.fintype f.b)) _ _ _ _ q34 :); have q36 := (Cost.map (Cost.pair q28 (Cost.pair q31 q35)) (@Call.bus_mk f.b f.w) :);
        have q37 := (Cost.map q36 (@Gates.someOpt (Call f.b f.w) Call.bus) :); (@Cost.itePin _ _ _ _ _ _ _ _ _ _ _ (@instFinitePinOption _ _ (@Call.bus_pin f.b f.w)) q24 q37 q38 :)
      have q41 := Cost.bind (Cost.map (Cost.pair q11 q10) q12) (Cost.bind q21 (@Cost.lam _ _ _ q1 _ _ _ _ q40))
      exact Cost.le q41 q0))
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Focus.hop f * c.S ^ shield 10000
   let q3 := count c
   have q4 := @Finite.instProd _ _ (@Finite.of_fintype (Fin q3) (Fin.fintype q3)) (@Finite.of_fintype (Fin f.b) (Fin.fintype f.b))
   let q5 := tally fun (i : Fin q3 × Fin f.b) => OfNat.ofNat (nat_lit 0)
   let q6 := q5 + q5
   let q7 := 0 + q6
   let q8 := pairCost (Fin q3 × Fin f.b) (Fin q3) (Fin f.b)
   let q9 := q7 + q8
   let q10 := 0 + (q5 + 0)
   let q11 := pairCost (Fin q3 × Fin f.b) (Fin q3) (Fin f.w → Bool)
   let q12 := q10 + q11
   have q13 := @Finite.of_fintype (Fin q3) (Fin.fintype q3)
   have q14 := @Finite.of_fintype (Fin f.b) (Fin.fintype f.b)
   let q15 := tally fun (i : Fin f.b) => OfNat.ofNat (nat_lit 0)
   let q16 := q15 + q15
   let q17 := q15 + q16
   let q18 := q17 + 0
   let q19 := q18 + 0
   let q20 := q19 + 0
   let q21 := 0 + q20
   let q22 := 4 * width (Option (Call f.b f.w))
   let q23 := q21 + q22
   let q24 := tally fun (i : Fin q3) => q23
   let q25 := q12 + q24
   let q26 := q9 + q25
   let q28 := 2 ^ f.bits
   let q29 := Oom.dot (Int.ofNat 1) (Oom.V q28) Oom.dotZ
   let q30 := Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) Oom.dotU q29
   let q32 := Oom.dot (Int.negSucc 0) (Oom.V q28) Oom.dotZ
   have q35 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000105000000000000009999999999999999999999999999999999999999999999999999999999999999999999999999)
   have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 (Oom.V q28) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q37 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000105000000000000009999999999999999999999999999999999999999999999999999999999999999999999999998)
   have q38 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.negSucc 105000000000000009999999999999999999999999999999999999999999999999999999999999999999999999998)
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q37
   have q42 := fun (q27 : Oom.Miss false q30 → False) (q31 : Oom.Miss true (Oom.dot (Int.negSucc 105000000000000009999999999999999999999999999999999999999999999999999999999999999999999999998) Oom.dotU q32) → False) => have q40 := (fun
     (q34 : Oom.Holds false q30) => have q39 := (Oom.fuse_pos _ _ _ _ _ _ q38 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q34 :); (q31 q39 :) :);
     (Oom.pivot _ _ (fun (q33 : Oom.Miss false q30) => q27 q33) q40 :)
   let q44 := Oom.V c.R0
   let q45 := Oom.dot (Int.negSucc 999999999999999999999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) q44 Oom.dotZ)
   have q50 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q51 := Oom.fuse_left _ _ _ _ _ _ q50 (Oom.V q28) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q52 := Oom.fuse_cancel _ _ _ _ _ _ q51 q44 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q53 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
   have q54 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999)
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q53
   have q58 := fun (q43 : Oom.Miss false q45 → False) (q46 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q44 q29)) → False) (q47 : Oom.Miss false q30) => have q56 := (fun
     (q49 : Oom.Holds false q45) => have q55 := (Oom.fuse_pos _ _ _ _ _ _ q54 rfl rfl rfl false _ q47 q49 :); (q46 q55 :) :); (Oom.pivot _ _ (fun (q48 : Oom.Miss false q45) => q43 q48) q56 :)
   let q60 := Oom.V (shield 1000000000000000000 * c.M)
   have q62 := fun (q59 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q44 (Oom.dot (Int.negSucc 0) q60 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q60 q44 _ _ rfl) q59)
   have q63 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q64 := Oom.fuse_left _ _ _ _ _ _ q63 q60 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q65 := Oom.fuse_cancel _ _ _ _ _ _ q64 q44 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q66 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
   have q67 := Oom.fuse_both _ _ _ _ _ _ q65 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q66
   have q68 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
   have q69 := Oom.fuse_left _ _ _ _ _ _ q68 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 q60 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q66
   have q72 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q73 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
   have q77 := fun (q75 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q75)
   have q78 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
   have q79 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q78)
   have q80 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
   have q82 := Oom.fuse_pos _ _ _ _ _ _ q81 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q79
   have q83 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
   have q86 := Oom.fuse_neg _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q82
   have q87 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q77 q86)
   have q88 := Oom.fuse_pos _ _ _ _ _ _ q74 rfl rfl rfl true _ Oom.miss_zero q87
   have q89 := Oom.fuse_neg _ _ _ _ _ _ q71 rfl rfl rfl false false q88
   have q90 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q60 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (@shield_eq _)) q89
   have q91 := Oom.fuse_cancel _ _ _ _ _ _ q72 q60 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
   have q93 := Oom.fuse_pos _ _ _ _ _ _ q92 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q90)
   have q94 := Oom.fuse_neg _ _ _ _ _ _ q67 rfl rfl rfl false false q93
   let q96 := Oom.V c.S
   let q97 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q96 (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999) q44 Oom.dotZ))
   have q102 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q103 := Oom.fuse_left _ _ _ _ _ _ q102 (Oom.V q28) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q104 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
   have q105 := Oom.fuse_right _ _ _ _ _ _ q103 q44 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q104
   have q106 := Oom.fuse_cancel _ _ _ _ _ _ q105 q96 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q107 := Oom.fuse_both _ _ _ _ _ _ q106 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q111 := fun (q95 : Oom.Miss false q97 → False) (q98 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q96 q29)) → False)
     (q99 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q44 q29))) => have q109 := (fun
     (q101 : Oom.Holds false q97) => have q108 := (Oom.fuse_pos _ _ _ _ _ _ q107 rfl rfl rfl false _ q99 q101 :); (q98 q108 :) :); (Oom.pivot _ _ (fun (q100 : Oom.Miss false q97) => q95 q100) q109 :)
   let q113 := Oom.V (shield 1000000000000000000 * c.dS)
   have q115 := fun (q112 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q96 (Oom.dot (Int.negSucc 0) q113 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q113 q96 _ _ rfl) q112)
   have q116 := Oom.fuse_right _ _ _ _ _ _ q63 q44 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
   have q117 := Oom.fuse_left _ _ _ _ _ _ q116 q113 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q118 := Oom.fuse_cancel _ _ _ _ _ _ q117 q96 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q119 := Oom.fuse_both _ _ _ _ _ _ q118 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q120 := Oom.fuse_right _ _ _ _ _ _ q68 q44 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
   have q121 := Oom.fuse_left _ _ _ _ _ _ q120 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
   have q122 := Oom.fuse_cancel _ _ _ _ _ _ q121 q113 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q125 := Oom.V (shield 1000000000000000000 * c.R)
   have q127 := fun (q124 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q125 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q125 _ _ _ rfl) q124)
   have q128 := Oom.fuse_right _ _ _ _ _ _ q63 q44 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
   have q129 := Oom.fuse_left _ _ _ _ _ _ q128 q125 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q130 := Oom.fuse_cancel _ _ _ _ _ _ q129 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q131 := Oom.fuse_both _ _ _ _ _ _ q130 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q132 := Oom.fuse_right _ _ _ _ _ _ q68 q44 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q133 := Oom.fuse_left _ _ _ _ _ _ q132 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q134 := Oom.fuse_cancel _ _ _ _ _ _ q133 q125 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q135 := Oom.fuse_both _ _ _ _ _ _ q134 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q138 := fun (q136 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.R0)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q136)
   have q139 := Oom.fuse_right _ _ _ _ _ _ q63 q44 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q140 := Oom.fuse_left _ _ _ _ _ _ q139 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q141 := Oom.fuse_cancel _ _ _ _ _ _ q140 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q142 := Oom.fuse_both _ _ _ _ _ _ q141 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q143 := Oom.fuse_cancel _ _ _ _ _ _ q72 q44 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q144 := Oom.fuse_cancel _ _ _ _ _ _ q143 (Oom.V (shield 1000000000000000000 * c.R0)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q146 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R0)) (Oom.dot (Int.negSucc 999999999999999999) q44 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q147 := Oom.fuse_pos _ _ _ _ _ _ q145 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q146
   have q148 := Oom.fuse_neg _ _ _ _ _ _ q142 rfl rfl rfl false false q147
   have q149 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q138 q148)
   have q150 := Oom.fuse_cancel _ _ _ _ _ _ q143 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q151 := Oom.fuse_both _ _ _ _ _ _ q150 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q152 := Oom.fuse_pos _ _ _ _ _ _ q151 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q149
   have q153 := Oom.fuse_neg _ _ _ _ _ _ q135 rfl rfl rfl false false q152
   have q154 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q125 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q153
   have q155 := Oom.fuse_cancel _ _ _ _ _ _ q72 q44 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
   have q156 := Oom.fuse_cancel _ _ _ _ _ _ q155 q125 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q157 := Oom.fuse_both _ _ _ _ _ _ q156 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q158 := Oom.fuse_pos _ _ _ _ _ _ q157 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q154)
   have q159 := Oom.fuse_neg _ _ _ _ _ _ q131 rfl rfl rfl false false q158
   have q160 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q127 q159)
   have q161 := Oom.fuse_cancel _ _ _ _ _ _ q155 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q162 := Oom.fuse_both _ _ _ _ _ _ q161 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q163 := Oom.fuse_pos _ _ _ _ _ _ q162 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q160
   have q164 := Oom.fuse_neg _ _ _ _ _ _ q123 rfl rfl rfl false false q163
   have q165 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q113 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q164
   have q166 := Oom.fuse_cancel _ _ _ _ _ _ q72 q44 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
   have q167 := Oom.fuse_cancel _ _ _ _ _ _ q166 q113 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q168 := Oom.fuse_both _ _ _ _ _ _ q167 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q169 := Oom.fuse_pos _ _ _ _ _ _ q168 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q165)
   have q170 := Oom.fuse_neg _ _ _ _ _ _ q119 rfl rfl rfl false false q169
   let q172 := Oom.V c.dp
   let q173 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q172 (Oom.dot (Int.negSucc 999999999999999999) q96 Oom.dotZ))
   have q178 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q179 := Oom.fuse_left _ _ _ _ _ _ q178 (Oom.V q28) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q180 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
   have q181 := Oom.fuse_right _ _ _ _ _ _ q179 q96 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q180
   have q182 := Oom.fuse_cancel _ _ _ _ _ _ q181 q172 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q187 := fun (q171 : Oom.Miss false q173 → False) (q174 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999) q172 q29)) → False) (q175 : Oom.Miss false
     (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q96 q29))) => have q185 := (fun (q177 : Oom.Holds false q173) =>
     have q184 := (Oom.fuse_pos _ _ _ _ _ _ q183 rfl rfl rfl false _ q175 q177 :); (q174 q184 :) :); (Oom.pivot _ _ (fun (q176 : Oom.Miss false q173) => q171 q176) q185 :)
   have q190 := fun (q188 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q172 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q172 _ _ rfl) q188)
   have q191 := Oom.fuse_right _ _ _ _ _ _ q63 q96 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q192 := Oom.fuse_left _ _ _ _ _ _ q191 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q193 := Oom.fuse_cancel _ _ _ _ _ _ q192 q172 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q194 := Oom.fuse_both _ _ _ _ _ _ q193 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q195 := Oom.fuse_cancel _ _ _ _ _ _ q72 q96 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q196 := Oom.fuse_cancel _ _ _ _ _ _ q195 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q197 := Oom.fuse_both _ _ _ _ _ _ q196 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q198 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot (Int.negSucc 999999999999999999) q96 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q199 := Oom.fuse_pos _ _ _ _ _ _ q197 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q198
   have q200 := Oom.fuse_neg _ _ _ _ _ _ q194 rfl rfl rfl false false q199
   let q202 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.s) (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999) q172 Oom.dotZ))
   have q207 := Oom.fuse_left _ _ _ _ _ _ q72 (Oom.V q28) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q208 := Oom.fuse_right _ _ _ _ _ _ q207 q172 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
   have q209 := Oom.fuse_cancel _ _ _ _ _ _ q208 (Oom.V c.s) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q210 := Oom.fuse_both _ _ _ _ _ _ q209 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q214 := fun (q201 : Oom.Miss false q202 → False) (q203 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V c.s) q29)) → False) (q204 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 999999999999999999999999999999999999999999999999999999) q172 q29))) => have q212 := (fun (q206 : Oom.Holds false q202) => have q211 := (Oom.fuse_pos _ _ _ _ _ _ q210 rfl rfl rfl false _ q204 q206 :); (q203 q211 :) :);
     (Oom.pivot _ _ (fun (q205 : Oom.Miss false q202) => q201 q205) q212 :)
   let q216 := Oom.V (shield 1000000000000000000 * c.dT)
   have q218 := fun (q215 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.s) (Oom.dot (Int.negSucc 0) q216 Oom.dotZ)))) => Oom.Laws.V_le _ _ (s_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q216 _ _ _ rfl) q215)
   have q219 := Oom.fuse_right _ _ _ _ _ _ q63 q172 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
   have q220 := Oom.fuse_left _ _ _ _ _ _ q219 q216 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q221 := Oom.fuse_cancel _ _ _ _ _ _ q220 (Oom.V c.s) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q222 := Oom.fuse_both _ _ _ _ _ _ q221 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q223 := Oom.fuse_right _ _ _ _ _ _ q68 q172 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
   have q224 := Oom.fuse_left _ _ _ _ _ _ q223 (Oom.V c.dT) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
   have q225 := Oom.fuse_cancel _ _ _ _ _ _ q224 q216 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q226 := Oom.fuse_both _ _ _ _ _ _ q225 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q228 := Oom.V (shield 1000000000000000000 * c.dJ)
   have q230 := fun (q227 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dT) (Oom.dot (Int.negSucc 0) q228 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q228 _ _ _ rfl) q227)
   have q231 := Oom.fuse_right _ _ _ _ _ _ q63 q172 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
   have q232 := Oom.fuse_left _ _ _ _ _ _ q231 q228 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q233 := Oom.fuse_cancel _ _ _ _ _ _ q232 (Oom.V c.dT) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q234 := Oom.fuse_both _ _ _ _ _ _ q233 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q235 := Oom.fuse_right _ _ _ _ _ _ q68 q172 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q236 := Oom.fuse_left _ _ _ _ _ _ q235 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q237 := Oom.fuse_cancel _ _ _ _ _ _ q236 q228 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q238 := Oom.fuse_both _ _ _ _ _ _ q237 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q241 := fun (q239 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q239)
   have q242 := Oom.fuse_right _ _ _ _ _ _ q63 q172 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q243 := Oom.fuse_left _ _ _ _ _ _ q242 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q244 := Oom.fuse_cancel _ _ _ _ _ _ q243 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q245 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q246 := Oom.fuse_cancel _ _ _ _ _ _ q72 q172 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q247 := Oom.fuse_cancel _ _ _ _ _ _ q246 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q249 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot (Int.negSucc 999999999999999999) q172 Oom.dotZ)))
     (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
   have q250 := Oom.fuse_pos _ _ _ _ _ _ q248 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q249
   have q251 := Oom.fuse_neg _ _ _ _ _ _ q245 rfl rfl rfl false false q250
   have q252 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q241 q251)
   have q253 := Oom.fuse_cancel _ _ _ _ _ _ q246 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q254 := Oom.fuse_both _ _ _ _ _ _ q253 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q255 := Oom.fuse_pos _ _ _ _ _ _ q254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q252
   have q256 := Oom.fuse_neg _ _ _ _ _ _ q238 rfl rfl rfl false false q255
   have q257 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q228 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q256
   have q258 := Oom.fuse_cancel _ _ _ _ _ _ q72 q172 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
   have q259 := Oom.fuse_cancel _ _ _ _ _ _ q258 q228 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q260 := Oom.fuse_both _ _ _ _ _ _ q259 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q261 := Oom.fuse_pos _ _ _ _ _ _ q260 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q257)
   have q262 := Oom.fuse_neg _ _ _ _ _ _ q234 rfl rfl rfl false false q261
   have q263 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q230 q262)
   have q264 := Oom.fuse_cancel _ _ _ _ _ _ q258 (Oom.V c.dT) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q265 := Oom.fuse_both _ _ _ _ _ _ q264 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q266 := Oom.fuse_pos _ _ _ _ _ _ q265 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q263
   have q267 := Oom.fuse_neg _ _ _ _ _ _ q226 rfl rfl rfl false false q266
   have q268 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q216 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dT) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q267
   have q269 := Oom.fuse_cancel _ _ _ _ _ _ q72 q172 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
   have q270 := Oom.fuse_cancel _ _ _ _ _ _ q269 q216 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q271 := Oom.fuse_both _ _ _ _ _ _ q270 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q272 := Oom.fuse_pos _ _ _ _ _ _ q271 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q268)
   have q273 := Oom.fuse_neg _ _ _ _ _ _ q222 rfl rfl rfl false false q272
   let q275 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V f.d) (Oom.dot (Int.negSucc 0) (Oom.V c.s) Oom.dotZ))
   have q280 := Oom.fuse_right _ _ _ _ _ _ q207 (Oom.V c.s) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q281 := Oom.fuse_cancel _ _ _ _ _ _ q280 (Oom.V f.d) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q282 := Oom.fuse_both _ _ _ _ _ _ q281 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q286 := fun (q274 : Oom.Miss false q275 → False) (q276 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V f.d) q29)) → False) (q277 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) (Oom.V c.s) q29))) => have q284 := (fun (q279 : Oom.Holds false q275) => have q283 := (Oom.fuse_pos _ _ _ _ _ _ q282 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q277 q279 :); (q276 q283 :) :);
     (Oom.pivot _ _ (fun (q278 : Oom.Miss false q275) => q274 q278) q284 :)
   have q289 := fun (q287 : Oom.Miss false q275) => Oom.Laws.V_le _ _ (@Focus.d_low c f) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q287)
   have q290 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (@Focus.binary c f))
   have q291 := Oom.combine _ _ _ q214 (Oom.FM.Forward.lift1 _ _ q218 q273) (Oom.combine _ _ _ q286 q289 q290)
   have q292 := Oom.combine _ _ _ q187 (Oom.FM.Forward.lift1 _ _ q190 q200) q291
   have q293 := Oom.combine _ _ _ q111 (Oom.FM.Forward.lift1 _ _ q115 q170) q292
   have q294 := Oom.combine _ _ _ q58 (Oom.FM.Forward.lift1 _ _ q62 q94) q293
   let q297 := Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 9999999999999999999999999999999999979999) q44 Oom.dotZ)
   let q298 := Oom.dot (Int.negSucc 9999999999999999999999999999999999819999) q44 Oom.dotZ
   let q299 := Oom.dot (Int.ofNat 1000013) Oom.dotU q298
   have q303 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999980000) (Int.ofNat 9999999999999999999999999999999999979999999999999999999999999999999999999993)
   have q304 := Oom.fuse_cancel _ _ _ _ _ _ q303 q44 (Int.negSucc 9999999999999999999999999999999999979999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q305 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999979999999999999999999999999999999999999992)
   have q306 := Oom.fuse_both _ _ _ _ _ _ q304 Oom.dotU (Int.ofNat 7) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q305
   have q308 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000010000000000000000000000000000000000000000) (Int.ofNat 1)
   have q309 := Oom.fuse_left _ _ _ _ _ _ q308 (Oom.V q28) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q310 := Oom.fuse_cancel _ _ _ _ _ _ q309 q44 (Int.negSucc 105000000000000009999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q311 := @Eq.refl ℤ (Int.negSucc 105000000000000009999999999999999999999999999999999999999999999999999999999999999999999999998)
   have q312 := Oom.fuse_both _ _ _ _ _ _ q310 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 105000000000000009999999999999999999999999999999999999999999999999999999999999999999999999998) q311
   have q314 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999999999999999999999820000) (Int.ofNat 9999999999999999999999999999999999819999999999999999999999999999999998999987)
   have q315 := Oom.fuse_cancel _ _ _ _ _ _ q314 q44 (Int.negSucc 9999999999999999999999999999999999819999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q316 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999819999999999999999999999999999999998999986)
   have q317 := Oom.fuse_both _ _ _ _ _ _ q315 Oom.dotU (Int.ofNat 1000013) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q316
   have q319 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000009999999999999999999999999999999999820000) (Int.ofNat 104000000000000009999999999999999999999999999999999819999999999999999999999999999999998999987)
   have q320 := Oom.fuse_cancel _ _ _ _ _ _ q319 q44 (Int.negSucc 104000000000000009999999999999999999999999999999999819999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q321 := @Eq.refl ℤ (Int.negSucc 104000000000000009999999999999999999999999999999999819999999999999999999999999999999998999986)
   have q322 := Oom.fuse_both _ _ _ _ _ _ q320 Oom.dotU (Int.ofNat 1000013) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q321
   have q324 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105000000000000009999999999999999999999999999999999819999) (Int.ofNat 105000000000000009999999999999999999999999999999999819998999999999999999999999999999998999972)
   have q325 := Oom.fuse_cancel _ _ _ _ _ _ q324 q44 (Int.negSucc 105000000000000009999999999999999999999999999999999819998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q326 := @Eq.refl ℤ (Int.negSucc 105000000000000009999999999999999999999999999999999819998999999999999999999999999999998999971)
   have q327 := Oom.fuse_both _ _ _ _ _ _ q325 Oom.dotU (Int.ofNat 1000028) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q326
   have q331 := fun (q295 : Oom.Miss false q45 → False) (q296 : Oom.Miss true q297 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000009999999999999999999999999999999999999999) q44 q32)) → Oom.Miss true q299 → Oom.Miss true (Oom.dot (Int.ofNat 1000013) Oom.dotU (Oom.dot
     (Int.negSucc 104000000000000009999999999999999999999999999999999819999) q44 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 1000028) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000009999999999999999999999999999999999819998) q44 Oom.dotZ)) → False) (q300 : Oom.Miss true (Oom.dot
     (Int.negSucc 105000000000000009999999999999999999999999999999999999999999999999999999999999999999999999998) Oom.dotU q32)) => have q329 := (fun (q302 : Oom.Holds false q45) => have q307 := (Oom.fuse_pos _ _ _ _ _ _ q306
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q302 :); have q313 := (Oom.fuse_pos _ _ _ _ _ _ q312 rfl rfl rfl true _ q300 q302 :);
     have q318 := (Oom.fuse_pos _ _ _ _ _ _ q317 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q302 :); have q323 := (Oom.fuse_pos _ _ _ _ _ _ q322 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q302 :); have q328 := (Oom.fuse_pos _ _ _ _ _ _ q327 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
     (Int.negSucc 0) rfl) q302 :); (q296 q307 q313 q318 q323 q328 :) :); (Oom.pivot _ _ (fun (q301 : Oom.Miss false q45) => q295 q301) q329 :)
   let q334 := Oom.dot (Int.negSucc 9999999999999999999999999999999999999999) q44 q32
   let q335 := Oom.dot (Int.negSucc 103) q96 q298
   let q336 := Oom.dot (Int.ofNat 1000013) Oom.dotU q335
   let q337 := Oom.dot (Int.negSucc 9999999999999999999999999999999999819998) q44 Oom.dotZ
   have q345 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 105) (Int.ofNat 1)
   have q346 := Oom.fuse_left _ _ _ _ _ _ q345 (Oom.V q28) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q347 := Oom.fuse_both _ _ _ _ _ _ q346 q44 (Int.negSucc 9999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
     (Int.negSucc 105000000000000009999999999999999999999999999999999999999) rfl
   have q348 := Oom.fuse_cancel _ _ _ _ _ _ q347 q96 (Int.negSucc 104) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q349 := Oom.fuse_both _ _ _ _ _ _ q348 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q351 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104) (Int.ofNat 1)
   have q352 := Oom.fuse_both _ _ _ _ _ _ q351 q44 (Int.negSucc 9999999999999999999999999999999999819999) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
     (Int.negSucc 104000000000000009999999999999999999999999999999999819999) rfl
   have q353 := Oom.fuse_cancel _ _ _ _ _ _ q352 q96 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q354 := Oom.fuse_both _ _ _ _ _ _ q353 Oom.dotU (Int.ofNat 1000013) (Int.ofNat 0) (Int.ofNat 1000013) (@Eq.refl ℤ (Int.ofNat 1000013))
   have q356 := Oom.fuse_both _ _ _ _ _ _ q345 q44 (Int.negSucc 9999999999999999999999999999999999819998) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
     (Int.negSucc 105000000000000009999999999999999999999999999999999819998) rfl
   have q357 := Oom.fuse_cancel _ _ _ _ _ _ q356 q96 (Int.negSucc 104) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q358 := Oom.fuse_both _ _ _ _ _ _ q357 Oom.dotU (Int.ofNat 1000028) (Int.ofNat 0) (Int.ofNat 1000028) (@Eq.refl ℤ (Int.ofNat 1000028))
   have q362 := fun (q332 : Oom.Miss false q97 → False) (q333 : Oom.Miss true q297 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 104) q96 q334)) → Oom.Miss true q299 → Oom.Miss true q336 → Oom.Miss true (Oom.dot
     (Int.ofNat 1000028) Oom.dotU (Oom.dot (Int.negSucc 104) q96 q337)) → False) (q338 : Oom.Miss true q297) (q339 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000009999999999999999999999999999999999999999) q44 q32))) (q340 : Oom.Miss true q299) (q341 : Oom.Miss true (Oom.dot (Int.ofNat 1000013) Oom.dotU (Oom.dot
     (Int.negSucc 104000000000000009999999999999999999999999999999999819999) q44 Oom.dotZ))) (q342 : Oom.Miss true (Oom.dot (Int.ofNat 1000028) Oom.dotU (Oom.dot
     (Int.negSucc 105000000000000009999999999999999999999999999999999819998) q44 Oom.dotZ))) => have q360 := (fun (q344 : Oom.Holds false q97) => have q350 := (Oom.fuse_pos _ _ _ _ _ _ q349 rfl rfl rfl true _ q339 q344 :);
     have q355 := (Oom.fuse_pos _ _ _ _ _ _ q354 rfl rfl rfl true _ q341 q344 :); have q359 := (Oom.fuse_pos _ _ _ _ _ _ q358 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q342 q344 :);
     (q333 q338 q350 q340 q355 q359 :) :); (Oom.pivot _ _ (fun (q343 : Oom.Miss false q97) => q332 q343) q360 :)
   let q364 := Oom.V f.bits
   let q365 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q364 (Oom.dot (Int.negSucc 0) q96 Oom.dotZ))
   let q367 := Oom.dot (Int.negSucc 103) q96 q334
   let q368 := Oom.dot (Int.negSucc 0) q364 q367
   let q369 := Oom.dot (Int.ofNat 1) Oom.dotU q368
   have q377 := Oom.fuse_left _ _ _ _ _ _ q72 (Oom.V q28) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q378 := Oom.fuse_left _ _ _ _ _ _ q377 q44 (Int.negSucc 9999999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999) rfl
   have q379 := Oom.fuse_both _ _ _ _ _ _ q378 q96 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
   have q380 := Oom.fuse_cancel _ _ _ _ _ _ q379 q364 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q381 := Oom.fuse_both _ _ _ _ _ _ q380 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q383 := Oom.fuse_left _ _ _ _ _ _ q72 q44 (Int.negSucc 9999999999999999999999999999999999819998) (Int.negSucc 9999999999999999999999999999999999819998) rfl
   have q384 := Oom.fuse_both _ _ _ _ _ _ q383 q96 (Int.negSucc 103) (Int.negSucc 0) (Int.negSucc 104) rfl
   have q385 := Oom.fuse_cancel _ _ _ _ _ _ q384 q364 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q386 := Oom.fuse_both _ _ _ _ _ _ q385 Oom.dotU (Int.ofNat 1000028) (Int.ofNat 0) (Int.ofNat 1000028) (@Eq.refl ℤ (Int.ofNat 1000028))
   have q390 := fun (q363 : Oom.Miss false q365 → False) (q366 : Oom.Miss true q297 → Oom.Miss true q369 → Oom.Miss true q299 → Oom.Miss true q336 → Oom.Miss true (Oom.dot (Int.ofNat 1000028) Oom.dotU (Oom.dot (Int.negSucc 0) q364 (Oom.dot
     (Int.negSucc 103) q96 q337))) → False) (q370 : Oom.Miss true q297) (q371 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 104) q96 q334))) (q372 : Oom.Miss true q299) (q373 : Oom.Miss true q336)
     (q374 : Oom.Miss true (Oom.dot (Int.ofNat 1000028) Oom.dotU (Oom.dot (Int.negSucc 104) q96 q337))) => have q388 := (fun (q376 : Oom.Holds false q365) => have q382 := (Oom.fuse_pos _ _ _ _ _ _ q381 rfl rfl rfl true _ q371 q376 :);
     have q387 := (Oom.fuse_pos _ _ _ _ _ _ q386 rfl rfl rfl true _ q374 q376 :); (q366 q370 q382 q372 q373 q387 :) :); (Oom.pivot _ _ (fun (q375 : Oom.Miss false q365) => q363 q375) q388 :)
   let q392 := Oom.L c.s
   let q393 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q392 (Oom.dot (Int.negSucc 0) q96 Oom.dotZ))
   let q395 := Oom.dot (Int.ofNat 1) q364 Oom.dotZ
   have q399 := Oom.fuse_right _ _ _ _ _ _ q72 q96 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q400 := Oom.fuse_left _ _ _ _ _ _ q399 q364 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q401 := Oom.fuse_cancel _ _ _ _ _ _ q400 q392 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q402 := Oom.fuse_both _ _ _ _ _ _ q401 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q406 := fun (q391 : Oom.Miss false q393 → False) (q394 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q392 q395)) → False) (q396 : Oom.Miss false q365) => have q404 := (fun (q398 : Oom.Holds false q393) =>
     have q403 := (Oom.fuse_pos _ _ _ _ _ _ q402 rfl rfl rfl false _ q396 q398 :); (q394 q403 :) :); (Oom.pivot _ _ (fun (q397 : Oom.Miss false q393) => q391 q397) q404 :)
   let q408 := Oom.L (2 ^ c.S)
   have q410 := fun (q407 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q392 (Oom.dot (Int.negSucc 0) q408 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.s_eq c)))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q408 q392 _ _ rfl) q407)
   have q411 := Oom.fuse_right _ _ _ _ _ _ q63 q96 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q412 := Oom.fuse_left _ _ _ _ _ _ q411 q408 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q413 := Oom.fuse_cancel _ _ _ _ _ _ q412 q392 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q414 := Oom.fuse_both _ _ _ _ _ _ q413 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q415 := Oom.fuse_cancel _ _ _ _ _ _ q72 q96 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q416 := Oom.fuse_cancel _ _ _ _ _ _ q415 q408 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q417 := Oom.fuse_both _ _ _ _ _ _ q416 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q418 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
   have q419 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q408 (Oom.dot (Int.negSucc 0) q96 Oom.dotZ))) q418
   have q420 := Oom.fuse_pos _ _ _ _ _ _ q417 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q419
   have q421 := Oom.fuse_neg _ _ _ _ _ _ q414 rfl rfl rfl false false q420
   let q423 := Oom.L f.d
   let q424 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q423 (Oom.dot (Int.negSucc 0) q392 Oom.dotZ))
   have q429 := Oom.fuse_left _ _ _ _ _ _ q72 q364 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q430 := Oom.fuse_right _ _ _ _ _ _ q429 q392 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q431 := Oom.fuse_cancel _ _ _ _ _ _ q430 q423 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q432 := Oom.fuse_both _ _ _ _ _ _ q431 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q436 := fun (q422 : Oom.Miss false q424 → False) (q425 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q423 q395)) → False) (q426 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q392 q395))) => have q434 := (fun (q428 : Oom.Holds false q424) => have q433 := (Oom.fuse_pos _ _ _ _ _ _ q432 rfl rfl rfl false _ q426 q428 :); (q425 q433 :) :);
     (Oom.pivot _ _ (fun (q427 : Oom.Miss false q424) => q422 q427) q434 :)
   have q439 := fun (q437 : Oom.Miss false q424) => Oom.Laws.L_leRow _ _ (@Focus.d_low c f) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q392 q423 _ _ rfl) q437)
   have q440 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.binary c f))
   have q441 := Oom.fuse_right _ _ _ _ _ _ q63 q364 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q442 := Oom.fuse_left _ _ _ _ _ _ q441 (Oom.L q28) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q443 := Oom.fuse_cancel _ _ _ _ _ _ q442 q423 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q444 := Oom.fuse_both _ _ _ _ _ _ q443 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q445 := Oom.fuse_cancel _ _ _ _ _ _ q72 q364 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q446 := Oom.fuse_cancel _ _ _ _ _ _ q445 (Oom.L q28) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q447 := Oom.fuse_both _ _ _ _ _ _ q446 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q448 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q28) q395)) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ q28))
   have q449 := Oom.fuse_pos _ _ _ _ _ _ q447 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q448
   have q450 := Oom.fuse_neg _ _ _ _ _ _ q444 rfl rfl rfl false false q449
   have q451 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q423 (Oom.dot (Int.ofNat 1) (Oom.L q28) Oom.dotZ)))) _ q440 q450
   have q452 := Oom.combine _ _ _ q406 (Oom.FM.Forward.lift1 _ _ q410 q421) (Oom.combine _ _ _ q436 q439 q451)
   let q454 := Oom.L c.R0
   let q455 := Oom.dot (Int.ofNat 1000028) Oom.dotU (Oom.dot (Int.ofNat 1) q454 (Oom.dot (Int.negSucc 0) q364 q335))
   have q465 := Oom.fuse_both _ _ _ _ _ _ q72 q44 (Int.ofNat 1) (Int.negSucc 9999999999999999999999999999999999819999) (Int.negSucc 9999999999999999999999999999999999819998) rfl
   have q466 := Oom.fuse_right _ _ _ _ _ _ q465 q96 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q467 := Oom.fuse_right _ _ _ _ _ _ q466 q364 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q468 := Oom.fuse_cancel _ _ _ _ _ _ q467 q454 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q469 := Oom.fuse_both _ _ _ _ _ _ q468 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000028) (Int.ofNat 1000028) rfl
   have q472 := fun (q453 : Oom.Miss true q297 → Oom.Miss true q369 → Oom.Miss true q299 → Oom.Miss true q455 → Oom.Miss true q336 → False) (q456 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q454 (Oom.dot
     (Int.ofNat 1) q44 Oom.dotZ))) → False) (q457 : Oom.Miss true q297) (q458 : Oom.Miss true q369) (q459 : Oom.Miss true q299) (q460 : Oom.Miss true q336) (q461 : Oom.Miss true (Oom.dot (Int.ofNat 1000028) Oom.dotU (Oom.dot
     (Int.negSucc 0) q364 (Oom.dot (Int.negSucc 103) q96 q337)))) => have q463 := (fun (q462 : Oom.Miss true q455) => q453 q457 q458 q459 q462 q460 :); have q471 := (fun (q464 : Oom.Holds true q455) =>
     have q470 := (Oom.fuse_pos _ _ _ _ _ _ q469 rfl rfl rfl false _ q461 q464 :); (q456 q470 :) :); (Oom.pivot _ _ q463 q471 :)
   let q474 := Nat.card (Fin q3)
   let q475 := (1 + q474) ^ 8
   let q476 := 2 ^ shield 1000000 * q475
   let q477 := Nat.card (Fin q3 × Fin f.b)
   let q478 := 1 + q477
   let q479 := q476 * q478
   let q480 := Oom.L q479
   let q481 := Oom.dot (Int.ofNat 1000009) Oom.dotU (Oom.dot (Int.negSucc 0) q480 (Oom.dot (Int.ofNat 180000) q44 q29))
   let q483 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q480 q334)
   let q484 := Oom.dot (Int.ofNat 19) Oom.dotU (Oom.dot (Int.ofNat 1) q480 (Oom.dot (Int.ofNat 1) q454 q368))
   let q485 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q480 q367)
   have q493 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.V q28) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q494 := Oom.fuse_both _ _ _ _ _ _ q493 q44 (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 180000) (Int.negSucc 9999999999999999999999999999999999819999) rfl
   have q495 := Oom.fuse_cancel _ _ _ _ _ _ q494 q480 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q496 := Oom.fuse_both _ _ _ _ _ _ q495 Oom.dotU (Int.ofNat 4) (Int.ofNat 1000009) (Int.ofNat 1000013) (@Eq.refl ℤ (Int.ofNat 1000013))
   have q498 := Oom.fuse_left _ _ _ _ _ _ q494 q96 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q499 := Oom.fuse_left _ _ _ _ _ _ q498 q364 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q500 := Oom.fuse_left _ _ _ _ _ _ q499 q454 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q501 := Oom.fuse_cancel _ _ _ _ _ _ q500 q480 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q502 := Oom.fuse_both _ _ _ _ _ _ q501 Oom.dotU (Int.ofNat 19) (Int.ofNat 1000009) (Int.ofNat 1000028) rfl
   have q504 := Oom.fuse_cancel _ _ _ _ _ _ q498 q480 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q505 := Oom.fuse_both _ _ _ _ _ _ q504 Oom.dotU (Int.ofNat 4) (Int.ofNat 1000009) (Int.ofNat 1000013) (@Eq.refl ℤ (Int.ofNat 1000013))
   have q509 := fun (q473 : Oom.Miss false q481 → False) (q482 : Oom.Miss true q297 → Oom.Miss true q369 → Oom.Miss true q483 → Oom.Miss true q484 → Oom.Miss true q485 → False) (q486 : Oom.Miss true q297) (q487 : Oom.Miss true q369)
     (q488 : Oom.Miss true q299) (q489 : Oom.Miss true q455) (q490 : Oom.Miss true q336) => have q507 := (fun (q492 : Oom.Holds false q481) => have q497 := (Oom.fuse_pos _ _ _ _ _ _ q496 rfl rfl rfl true _ q488 q492 :);
     have q503 := (Oom.fuse_pos _ _ _ _ _ _ q502 rfl rfl rfl true _ q489 q492 :); have q506 := (Oom.fuse_pos _ _ _ _ _ _ q505 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q490 q492 :);
     (q482 q486 q487 q497 q503 q506 :) :); (Oom.pivot _ _ (fun (q491 : Oom.Miss false q481) => q473 q491) q507 :)
   let q511 := Oom.L q478
   let q512 := Oom.L q476
   have q515 := fun (q510 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q480 (Oom.dot (Int.ofNat 1) q511 (Oom.dot (Int.ofNat 1) q512 Oom.dotZ))))) (q513 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q480 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q479)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q480 _ _ _ (@Oom.Order.step _ _ q512 q511 _ _ rfl) rfl) q510) q513
   have q516 := Oom.fuse_right _ _ _ _ _ _ q63 (Oom.V q28) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q517 := Oom.fuse_right _ _ _ _ _ _ q516 q44 (Int.ofNat 180000) (Int.negSucc 179999) rfl
   have q518 := Oom.fuse_left _ _ _ _ _ _ q517 q512 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q519 := Oom.fuse_left _ _ _ _ _ _ q518 q511 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q520 := Oom.fuse_cancel _ _ _ _ _ _ q519 q480 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q521 := Oom.fuse_both _ _ _ _ _ _ q520 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000009) (Int.negSucc 1000008) rfl
   have q522 := Oom.fuse_both _ _ _ _ _ _ q493 q44 (Int.negSucc 179999) (Int.ofNat 20000) (Int.negSucc 159999) rfl
   have q523 := Oom.fuse_left _ _ _ _ _ _ q522 q512 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q524 := Oom.fuse_cancel _ _ _ _ _ _ q523 q511 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q525 := Oom.fuse_both _ _ _ _ _ _ q524 Oom.dotU (Int.negSucc 1000008) (Int.ofNat 1) (Int.negSucc 1000007) (@Eq.refl ℤ (Int.negSucc 1000007))
   let q527 := Oom.L q475
   have q530 := fun (q526 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q512 (Oom.dot (Int.ofNat 1) q527 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ shield 1000000)) Oom.dotZ)))) :)) (q528 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q512 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q476)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q512 _ _ _ (@Oom.Order.step _ _ _ q527 _ _ rfl) rfl) q526) q528
   have q531 := Oom.fuse_right _ _ _ _ _ _ q63 q44 (Int.ofNat 160000) (Int.negSucc 159999) rfl
   have q532 := Oom.fuse_left _ _ _ _ _ _ q531 (Oom.L (2 ^ shield 1000000) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q533 := Oom.fuse_left _ _ _ _ _ _ q532 q527 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q534 := Oom.fuse_cancel _ _ _ _ _ _ q533 q512 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q535 := Oom.fuse_both _ _ _ _ _ _ q534 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000008) (Int.negSucc 1000007) rfl
   have q536 := Oom.fuse_cancel _ _ _ _ _ _ q72 q44 (Int.negSucc 159999) (Int.ofNat 160000) rfl
   have q537 := Oom.fuse_left _ _ _ _ _ _ q536 (Oom.L (2 ^ shield 1000000) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q538 := Oom.fuse_cancel _ _ _ _ _ _ q537 q527 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q539 := Oom.fuse_both _ _ _ _ _ _ q538 Oom.dotU (Int.negSucc 1000007) (Int.ofNat 8) (Int.negSucc 999999) (@Eq.refl ℤ (Int.negSucc 999999))
   have q540 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ shield 1000000 :))
   have q541 := And.left (Oom.Laws.V_num _ _ (shield_eq 1000000))
   have q542 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1000000) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000)) Oom.dotZ)) q541
   have q543 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.V (shield 1000000)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q544 := Oom.fuse_both _ _ _ _ _ _ q543 Oom.dotU (Int.negSucc 999999) (Int.ofNat 1000000) (Int.ofNat 0) rfl
   have q545 := Oom.fuse_pos _ _ _ _ _ _ q544 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q542
   have q546 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.V (shield 1000000)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q547 := Oom.fuse_cancel _ _ _ _ _ _ q546 (Oom.L (2 ^ shield 1000000) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q548 := Oom.fuse_both _ _ _ _ _ _ q547 Oom.dotU (Int.ofNat 0) (Int.ofNat 1000000) (Int.negSucc 999999) (@Eq.refl ℤ (Int.negSucc 999999))
   have q549 := Oom.fuse_neg _ _ _ _ _ _ q548 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q545
   have q550 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ shield 1000000)) (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000)) Oom.dotZ))) :) _ q540 q549
   have q551 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L (2 ^ shield 1000000) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q552 := Oom.fuse_both _ _ _ _ _ _ q551 Oom.dotU (Int.negSucc 999999) (Int.ofNat 1000000) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q553 := Oom.fuse_pos _ _ _ _ _ _ q552 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q550)
   have q554 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q475) _ (@Eq.refl ℕ 8) (@Eq.refl Bool true)
   have q555 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 8)
   have q556 := Oom.fuse_right _ _ _ _ _ _ q555 q44 (Int.ofNat 160000) (Int.negSucc 19999) rfl
   let q557 := Oom.L (1 + q474)
   have q558 := Oom.fuse_left _ _ _ _ _ _ q556 q557 (Int.ofNat 8) (Int.ofNat 1) rfl
   have q559 := Oom.fuse_cancel _ _ _ _ _ _ q558 q527 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q560 := Oom.fuse_both _ _ _ _ _ _ q559 Oom.dotU (Int.ofNat 0) (Int.ofNat 8) (Int.negSucc 0) rfl
   have q561 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (1 + q474)))
   have q562 := Oom.fuse_right _ _ _ _ _ _ q63 q44 (Int.ofNat 20000) (Int.negSucc 19999) rfl
   have q563 := Oom.fuse_left _ _ _ _ _ _ q562 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q564 := Oom.fuse_cancel _ _ _ _ _ _ q563 q557 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q565 := Oom.fuse_both _ _ _ _ _ _ q564 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q566 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20000)
   have q567 := Oom.fuse_left _ _ _ _ _ _ q566 q44 (Int.negSucc 19999) (Int.negSucc 0) rfl
   have q568 := Oom.fuse_cancel _ _ _ _ _ _ q567 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q569 := Oom.fuse_both _ _ _ _ _ _ q568 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q570 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000)
   have q571 := Oom.fuse_cancel _ _ _ _ _ _ q570 q44 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q572 := Oom.fuse_both _ _ _ _ _ _ q571 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
   have q573 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q62 q94)
   have q574 := Oom.fuse_pos _ _ _ _ _ _ q572 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q573
   have q575 := Oom.fuse_pos _ _ _ _ _ _ q569 rfl rfl rfl true _ q574 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
   have q576 := Oom.fuse_neg _ _ _ _ _ _ q565 rfl rfl rfl false false q575
   have q577 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin q3))
   have q578 := Oom.eq_le q3 _ (@Eq.refl ℕ (c.r0 ^ shield 20000 :))
   have q579 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r0 ^ shield 20000 :)) _ (shield_eq 20000) (@Eq.refl Bool true)
   have q580 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20000)
   have q581 := Oom.fuse_right _ _ _ _ _ _ q580 q44 (Int.ofNat 20000) (Int.negSucc 0) rfl
   have q582 := Oom.fuse_left _ _ _ _ _ _ q581 (Oom.L c.r0) (Int.ofNat 20000) (Int.ofNat 1) rfl
   let q583 := Oom.L (c.r0 ^ shield 20000)
   have q584 := Oom.fuse_cancel _ _ _ _ _ _ q582 q583 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q585 := Oom.fuse_both _ _ _ _ _ _ q584 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q586 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
   have q587 := Oom.fuse_right _ _ _ _ _ _ q63 q44 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q588 := Oom.fuse_left _ _ _ _ _ _ q587 (Oom.L (2 ^ c.R0) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q589 := Oom.fuse_cancel _ _ _ _ _ _ q588 (Oom.L c.r0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q590 := Oom.fuse_both _ _ _ _ _ _ q589 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q591 := Oom.fuse_cancel _ _ _ _ _ _ q72 q44 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q592 := Oom.fuse_cancel _ _ _ _ _ _ q591 (Oom.L (2 ^ c.R0) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q593 := Oom.fuse_both _ _ _ _ _ _ q592 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q594 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R0 :))
   have q595 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R0)) (Oom.dot (Int.ofNat 1) q44 Oom.dotZ)) :) q594
   have q596 := Oom.fuse_pos _ _ _ _ _ _ q593 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q595
   have q597 := Oom.fuse_neg _ _ _ _ _ _ q590 rfl rfl rfl false false q596
   let q598 := Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R0)) Oom.dotZ
   have q599 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.r0) q598))) _ q586 q597
   have q600 := Oom.fuse_cancel _ _ _ _ _ _ q591 (Oom.L c.r0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q601 := Oom.fuse_both _ _ _ _ _ _ q600 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q602 := Oom.fuse_pos _ _ _ _ _ _ q601 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q599)
   have q603 := Oom.fuse_neg _ _ _ _ _ _ q585 rfl rfl rfl false false q602
   have q604 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000) (Int.ofNat 20000000000000000000000000000000000000001)
   have q605 := Oom.fuse_cancel _ _ _ _ _ _ q604 q44 (Int.negSucc 19999) (Int.ofNat 1) rfl
   have q606 := Oom.fuse_both _ _ _ _ _ _ q605 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
   have q607 := Oom.fuse_pos _ _ _ _ _ _ q606 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q573
   have q608 := Oom.fuse_cancel _ _ _ _ _ _ q562 q583 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q609 := Oom.fuse_both _ _ _ _ _ _ q608 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q610 := Oom.fuse_neg _ _ _ _ _ _ q609 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q607
   have q611 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q583 (Oom.dot (Int.ofNat 20000) (Oom.L c.r0) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q583 Oom.dotZ))) _ q579 q603 q610
   have q612 := Oom.fuse_cancel _ _ _ _ _ _ q72 q44 (Int.negSucc 19999) (Int.ofNat 20000) rfl
   have q613 := Oom.fuse_cancel _ _ _ _ _ _ q612 q583 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q614 := Oom.fuse_both _ _ _ _ _ _ q613 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q615 := Oom.fuse_pos _ _ _ _ _ _ q614 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q611)
   have q616 := Oom.fuse_left _ _ _ _ _ _ q562 q583 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q617 := Oom.fuse_cancel _ _ _ _ _ _ q616 (Oom.L q3) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q618 := Oom.fuse_both _ _ _ _ _ _ q617 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q619 := Oom.fuse_neg _ _ _ _ _ _ q618 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q615
   have q620 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3) (Oom.dot (Int.ofNat 1) q583 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q578) q619
   have q621 := Oom.fuse_cancel _ _ _ _ _ _ q612 (Oom.L q3) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q622 := Oom.fuse_both _ _ _ _ _ _ q621 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q623 := Oom.fuse_pos _ _ _ _ _ _ q622 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q620)
   have q624 := Oom.fuse_left _ _ _ _ _ _ q562 (Oom.L q3) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q625 := Oom.fuse_cancel _ _ _ _ _ _ q624 (Oom.L q474) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q626 := Oom.fuse_both _ _ _ _ _ _ q625 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q627 := Oom.fuse_neg _ _ _ _ _ _ q626 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q623
   have q628 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q474) (Oom.dot (Int.ofNat 1) (Oom.L q3) Oom.dotZ)))) _ q577 q627
   have q629 := Oom.fuse_cancel _ _ _ _ _ _ q612 (Oom.L q474) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q630 := Oom.fuse_both _ _ _ _ _ _ q629 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q631 := Oom.fuse_pos _ _ _ _ _ _ q630 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q628)
   have q632 := Oom.fuse_left _ _ _ _ _ _ q562 (Oom.L q474) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q633 := Oom.fuse_cancel _ _ _ _ _ _ q632 q557 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q634 := Oom.fuse_both _ _ _ _ _ _ q633 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q635 := Oom.fuse_neg _ _ _ _ _ _ q634 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q631
   let q636 := Oom.dot (Int.ofNat 1) (Oom.L q474) Oom.dotZ
   have q637 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q557 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q557 q636))) _ q561 q576 q635
   have q638 := Oom.fuse_cancel _ _ _ _ _ _ q612 q557 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q639 := Oom.fuse_both _ _ _ _ _ _ q638 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q640 := Oom.fuse_pos _ _ _ _ _ _ q639 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q637)
   have q641 := Oom.fuse_neg _ _ _ _ _ _ q560 rfl rfl rfl false false q640
   have q642 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 160000) (Int.ofNat 160000000000000000000000000000000000000009)
   have q643 := Oom.fuse_cancel _ _ _ _ _ _ q642 q44 (Int.negSucc 159999) (Int.ofNat 1) rfl
   have q644 := Oom.fuse_both _ _ _ _ _ _ q643 Oom.dotU (Int.negSucc 8) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
   have q645 := Oom.fuse_pos _ _ _ _ _ _ q644 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q573
   have q646 := Oom.fuse_cancel _ _ _ _ _ _ q531 q527 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q647 := Oom.fuse_both _ _ _ _ _ _ q646 Oom.dotU (Int.negSucc 0) (Int.ofNat 8) (Int.negSucc 8) rfl
   have q648 := Oom.fuse_neg _ _ _ _ _ _ q647 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q645
   have q649 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q527 (Oom.dot (Int.ofNat 8) q557 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q527 Oom.dotZ))) _ q554 q641 q648
   have q650 := Oom.fuse_pos _ _ _ _ _ _ q539 rfl rfl rfl true _ q553 (Oom.FM.Forward.toHolds _ _ q649)
   have q651 := Oom.fuse_neg _ _ _ _ _ _ q535 rfl rfl rfl false false q650
   have q652 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 160000) (Int.ofNat 160000000000000000000000000000000001000009)
   have q653 := Oom.fuse_cancel _ _ _ _ _ _ q652 q44 (Int.negSucc 159999) (Int.ofNat 1) rfl
   have q654 := Oom.fuse_both _ _ _ _ _ _ q653 Oom.dotU (Int.negSucc 1000008) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
   have q655 := Oom.fuse_pos _ _ _ _ _ _ q654 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q573
   have q656 := Oom.fuse_cancel _ _ _ _ _ _ q531 q512 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q657 := Oom.fuse_both _ _ _ _ _ _ q656 Oom.dotU (Int.negSucc 0) (Int.ofNat 1000008) (Int.negSucc 1000008) rfl
   have q658 := Oom.fuse_neg _ _ _ _ _ _ q657 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q655
   have q659 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q530 q651 q658)
   have q660 := Oom.fuse_cancel _ _ _ _ _ _ q536 q512 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q661 := Oom.fuse_both _ _ _ _ _ _ q660 Oom.dotU (Int.negSucc 1000007) (Int.ofNat 1000008) (Int.ofNat 0) rfl
   have q662 := Oom.fuse_pos _ _ _ _ _ _ q661 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q659
   have q663 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q478))
   have q664 := Oom.fuse_right _ _ _ _ _ _ q516 q44 (Int.ofNat 20000) (Int.negSucc 19999) rfl
   have q665 := Oom.fuse_left _ _ _ _ _ _ q664 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q666 := Oom.fuse_cancel _ _ _ _ _ _ q665 q511 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q667 := Oom.fuse_both _ _ _ _ _ _ q666 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q668 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20000) (Int.ofNat 1)
   have q669 := Oom.fuse_left _ _ _ _ _ _ q668 (Oom.V q28) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q670 := Oom.fuse_cancel _ _ _ _ _ _ q669 q44 (Int.negSucc 19999) (Int.ofNat 1) rfl
   have q671 := Oom.fuse_both _ _ _ _ _ _ q670 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 19999999999999999999999999999999999999999) rfl
   have q672 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20000000000000000000000000000000000000000)
   have q673 := Oom.fuse_cancel _ _ _ _ _ _ q672 (Oom.V q28) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q674 := Oom.fuse_both _ _ _ _ _ _ q673 Oom.dotU (Int.negSucc 19999999999999999999999999999999999999999) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q675 := Oom.fuse_pos _ _ _ _ _ _ q674 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor q28))
   have q676 := Oom.fuse_pos _ _ _ _ _ _ q671 rfl rfl rfl true _ q675 q573
   have q677 := Oom.fuse_left _ _ _ _ _ _ q377 q44 (Int.negSucc 19999) (Int.negSucc 19999) rfl
   have q678 := Oom.fuse_cancel _ _ _ _ _ _ q677 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q679 := Oom.fuse_both _ _ _ _ _ _ q678 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q680 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
   have q681 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q680
   have q682 := Oom.fuse_pos _ _ _ _ _ _ q679 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q676 q681
   have q683 := Oom.fuse_neg _ _ _ _ _ _ q667 rfl rfl rfl false false q682
   let q685 := Nat.card (Fin f.b)
   let q686 := Oom.L (q474 * q685)
   let q687 := Oom.L q685
   have q690 := fun (q684 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q686 (Oom.dot (Int.ofNat 1) q687 q636)))) (q688 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q686 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q474 q685 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q686 _ _ _ (@Oom.Order.step _ _ _ q687 _ q636 rfl) rfl) q684) q688
   have q691 := Oom.fuse_left _ _ _ _ _ _ q664 (Oom.L q474) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q692 := Oom.fuse_left _ _ _ _ _ _ q691 q687 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q693 := Oom.fuse_cancel _ _ _ _ _ _ q692 q686 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q694 := Oom.fuse_both _ _ _ _ _ _ q693 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q695 := Oom.fuse_left _ _ _ _ _ _ q493 q44 (Int.negSucc 19999) (Int.negSucc 19999) rfl
   have q696 := Oom.fuse_left _ _ _ _ _ _ q695 (Oom.L q474) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q697 := Oom.fuse_cancel _ _ _ _ _ _ q696 q687 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q698 := Oom.fuse_both _ _ _ _ _ _ q697 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q699 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin f.b))
   have q700 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@Focus.b_eq c f))
   have q701 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ f.d :))
   have q702 := Oom.fuse_left _ _ _ _ _ _ q516 (Oom.V f.d) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q703 := Oom.L (2 ^ f.d)
   have q704 := Oom.fuse_cancel _ _ _ _ _ _ q702 q703 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q705 := Oom.fuse_both _ _ _ _ _ _ q704 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q706 := Oom.fuse_cancel _ _ _ _ _ _ q493 (Oom.V f.d) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q707 := Oom.fuse_both _ _ _ _ _ _ q706 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q708 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V f.d) q29)) q290
   have q709 := Oom.fuse_pos _ _ _ _ _ _ q707 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q708
   have q710 := Oom.fuse_neg _ _ _ _ _ _ q705 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q709
   have q711 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q703 (Oom.dot (Int.ofNat 1) (Oom.V f.d) Oom.dotZ)))) _ q701 q710
   have q712 := Oom.fuse_cancel _ _ _ _ _ _ q493 q703 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q713 := Oom.fuse_both _ _ _ _ _ _ q712 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q714 := Oom.fuse_pos _ _ _ _ _ _ q713 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q711)
   have q715 := Oom.fuse_left _ _ _ _ _ _ q516 q703 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q716 := Oom.fuse_cancel _ _ _ _ _ _ q715 (Oom.L f.b) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q717 := Oom.fuse_both _ _ _ _ _ _ q716 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q718 := Oom.fuse_neg _ _ _ _ _ _ q717 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q714
   have q719 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L f.b) (Oom.dot (Int.ofNat 1) q703 Oom.dotZ)))) _ q700 q718
   have q720 := Oom.fuse_cancel _ _ _ _ _ _ q493 (Oom.L f.b) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q721 := Oom.fuse_both _ _ _ _ _ _ q720 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q722 := Oom.fuse_pos _ _ _ _ _ _ q721 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q719)
   have q723 := Oom.fuse_left _ _ _ _ _ _ q516 (Oom.L f.b) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q724 := Oom.fuse_cancel _ _ _ _ _ _ q723 q687 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q725 := Oom.fuse_both _ _ _ _ _ _ q724 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q726 := Oom.fuse_neg _ _ _ _ _ _ q725 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q722
   have q727 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q687 (Oom.dot (Int.ofNat 1) (Oom.L f.b) Oom.dotZ)))) _ q699 q726
   have q728 := Oom.fuse_pos _ _ _ _ _ _ q698 rfl rfl rfl true _ q631 (Oom.FM.Forward.toHolds _ _ q727)
   have q729 := Oom.fuse_neg _ _ _ _ _ _ q694 rfl rfl rfl false false q728
   have q730 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20000000000000000000000000000000000000001)
   have q731 := Oom.fuse_cancel _ _ _ _ _ _ q730 (Oom.V q28) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q732 := Oom.fuse_both _ _ _ _ _ _ q731 Oom.dotU (Int.negSucc 20000000000000000000000000000000000000000) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q733 := Oom.fuse_pos _ _ _ _ _ _ q732 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor q28))
   have q734 := Oom.fuse_both _ _ _ _ _ _ q670 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 20000000000000000000000000000000000000000) rfl
   have q735 := Oom.fuse_pos _ _ _ _ _ _ q734 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q733 q573
   have q736 := Oom.fuse_cancel _ _ _ _ _ _ q664 q686 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q737 := Oom.fuse_both _ _ _ _ _ _ q736 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q738 := Oom.fuse_neg _ _ _ _ _ _ q737 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q735
   have q739 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q690 q729 q738)
   have q740 := Oom.fuse_cancel _ _ _ _ _ _ q493 q44 (Int.negSucc 19999) (Int.ofNat 20000) rfl
   have q741 := Oom.fuse_cancel _ _ _ _ _ _ q740 q686 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q742 := Oom.fuse_both _ _ _ _ _ _ q741 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q743 := Oom.fuse_pos _ _ _ _ _ _ q742 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q739
   let q744 := Oom.L q477
   have q745 := Oom.fuse_left _ _ _ _ _ _ q664 q686 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q746 := Oom.fuse_cancel _ _ _ _ _ _ q745 q744 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q747 := Oom.fuse_both _ _ _ _ _ _ q746 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q748 := Oom.fuse_neg _ _ _ _ _ _ q747 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q743
   have q749 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q744 (Oom.dot (Int.ofNat 1) q686 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q477 _ (@Oom.eq_le q477 _ (@Nat.card_prod _ _))) q748
   have q750 := Oom.fuse_cancel _ _ _ _ _ _ q740 q744 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q751 := Oom.fuse_both _ _ _ _ _ _ q750 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q752 := Oom.fuse_pos _ _ _ _ _ _ q751 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q749)
   have q753 := Oom.fuse_left _ _ _ _ _ _ q664 q744 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q754 := Oom.fuse_cancel _ _ _ _ _ _ q753 q511 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q755 := Oom.fuse_both _ _ _ _ _ _ q754 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q756 := Oom.fuse_neg _ _ _ _ _ _ q755 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q752
   have q757 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q511 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q511
     (Oom.dot (Int.ofNat 1) q744 Oom.dotZ)))) _ q663 q683 q756
   have q758 := Oom.fuse_pos _ _ _ _ _ _ q525 rfl rfl rfl true _ q662 (Oom.FM.Forward.toHolds _ _ q757)
   have q759 := Oom.fuse_neg _ _ _ _ _ _ q521 rfl rfl rfl false false q758
   have q760 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 180000) (Int.ofNat 1)
   have q761 := Oom.fuse_left _ _ _ _ _ _ q760 (Oom.V q28) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q762 := Oom.fuse_cancel _ _ _ _ _ _ q761 q44 (Int.negSucc 179999) (Int.ofNat 1) rfl
   have q763 := Oom.fuse_both _ _ _ _ _ _ q762 Oom.dotU (Int.negSucc 1000009) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 180000000000000000000000000000000001000009) rfl
   have q764 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 180000000000000000000000000000000001000010)
   have q765 := Oom.fuse_cancel _ _ _ _ _ _ q764 (Oom.V q28) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q766 := Oom.fuse_both _ _ _ _ _ _ q765 Oom.dotU (Int.negSucc 180000000000000000000000000000000001000009) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q767 := Oom.fuse_pos _ _ _ _ _ _ q766 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor q28))
   have q768 := Oom.fuse_pos _ _ _ _ _ _ q763 rfl rfl rfl true _ q767 q573
   have q769 := Oom.fuse_cancel _ _ _ _ _ _ q517 q480 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q770 := Oom.fuse_both _ _ _ _ _ _ q769 Oom.dotU (Int.negSucc 0) (Int.ofNat 1000009) (Int.negSucc 1000009) (@Eq.refl ℤ (Int.negSucc 1000009))
   have q771 := Oom.fuse_neg _ _ _ _ _ _ q770 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q768
   let q773 := 1 + width (Fin q3)
   let q774 := Oom.L q773
   let q775 := Oom.dot (Int.ofNat 1) q454 Oom.dotZ
   let q776 := Oom.dot (Int.ofNat 16) Oom.dotU (Oom.dot (Int.negSucc 0) q774 q775)
   let q778 := Oom.dot (Int.ofNat 1) q480 q368
   let q779 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q774 q778)
   have q787 := Oom.fuse_left _ _ _ _ _ _ q378 q96 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q788 := Oom.fuse_left _ _ _ _ _ _ q787 q364 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q789 := Oom.fuse_right _ _ _ _ _ _ q788 q454 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q790 := Oom.fuse_left _ _ _ _ _ _ q789 q480 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q791 := Oom.fuse_cancel _ _ _ _ _ _ q790 q774 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q792 := Oom.fuse_both _ _ _ _ _ _ q791 Oom.dotU (Int.ofNat 3) (Int.ofNat 16) (Int.ofNat 19) rfl
   have q796 := fun (q772 : Oom.Miss false q776 → False) (q777 : Oom.Miss true q297 → Oom.Miss true q369 → Oom.Miss true q483 → Oom.Miss true q484 → Oom.Miss true q485 → Oom.Miss true q779 → False) (q780 : Oom.Miss true q297)
     (q781 : Oom.Miss true q369) (q782 : Oom.Miss true q483) (q783 : Oom.Miss true q484) (q784 : Oom.Miss true q485) => have q794 := (fun (q786 : Oom.Holds false q776) =>
     have q793 := (Oom.fuse_pos _ _ _ _ _ _ q792 rfl rfl rfl true _ q783 q786 :); (q777 q780 q781 q782 q783 q784 q793 :) :); (Oom.pivot _ _ (fun (q785 : Oom.Miss false q776) => q772 q785) q794 :)
   have q797 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q773))
   have q798 := Oom.fuse_right _ _ _ _ _ _ q63 q454 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q799 := Oom.fuse_left _ _ _ _ _ _ q798 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q800 := Oom.fuse_cancel _ _ _ _ _ _ q799 q774 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q801 := Oom.fuse_both _ _ _ _ _ _ q800 Oom.dotU (Int.ofNat 1) (Int.ofNat 16) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
   have q802 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 133)
   have q803 := Oom.fuse_cancel _ _ _ _ _ _ q802 q454 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q804 := Oom.fuse_both _ _ _ _ _ _ q803 Oom.dotU (Int.negSucc 14) (Int.negSucc 117) (Int.negSucc 0) rfl
   let q806 := Oom.L (shield 1000000000000000000 * c.M)
   have q808 := fun (q805 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q454 (Oom.dot (Int.negSucc 0) q806 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q806 q454 _ _ rfl) q805)
   have q813 := fun (q809 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q806 (Oom.dot (Int.negSucc 0) (Oom.L c.M) (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))))) (q810 : Oom.Miss false
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ))) (q811 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.M) Oom.dotZ))) =>
     Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q806 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q809) q810 q811
   have q814 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q815 := Oom.fuse_left _ _ _ _ _ _ q814 (Oom.L c.M) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q816 := Oom.fuse_cancel _ _ _ _ _ _ q815 q806 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q817 := Oom.fuse_both _ _ _ _ _ _ q816 Oom.dotU (Int.ofNat 0) (Int.negSucc 117) (Int.ofNat 118) (@Eq.refl ℤ (Int.ofNat 118))
   have q820 := fun (q818 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.M) (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.M_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q818)
   have q821 := Oom.fuse_cancel _ _ _ _ _ _ q814 (Oom.L c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q822 := Oom.fuse_both _ _ _ _ _ _ q821 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
   have q823 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q824 := Oom.fuse_both _ _ _ _ _ _ q823 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
   have q825 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
   have q826 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) q825
   have q827 := Oom.fuse_pos _ _ _ _ _ _ q824 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q826
   have q828 := Oom.fuse_neg _ _ _ _ _ _ q822 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q827
   have q829 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q820 q828)
   have q830 := Oom.fuse_left _ _ _ _ _ _ q72 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q831 := Oom.fuse_cancel _ _ _ _ _ _ q830 (Oom.L c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q832 := Oom.fuse_both _ _ _ _ _ _ q831 Oom.dotU (Int.ofNat 118) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
   have q833 := Oom.fuse_pos _ _ _ _ _ _ q832 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q827 q829
   have q834 := Oom.fuse_neg _ _ _ _ _ _ q817 rfl rfl rfl false false q833
   have q835 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 60)
   have q836 := Oom.fuse_cancel _ _ _ _ _ _ q835 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q837 := Oom.fuse_both _ _ _ _ _ _ q836 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q838 := Oom.fuse_pos _ _ _ _ _ _ q837 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q826
   let q839 := Oom.dot (Int.negSucc 117) Oom.dotU (Oom.dot (Int.ofNat 1) q806 Oom.dotZ)
   have q840 := Oom.FM.Forward.constImp (Oom.Miss false q839) _ q838
   have q841 := Oom.fuse_cancel _ _ _ _ _ _ q835 (Oom.L c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q842 := Oom.fuse_both _ _ _ _ _ _ q841 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
   have q843 := Oom.fuse_pos _ _ _ _ _ _ q842 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q829
   have q844 := Oom.FM.Forward.constImp (Oom.Miss false q839) _ q843
   have q845 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q813 q834 q840 q844)
   have q846 := Oom.fuse_cancel _ _ _ _ _ _ q72 q806 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q847 := Oom.fuse_both _ _ _ _ _ _ q846 Oom.dotU (Int.ofNat 118) (Int.negSucc 117) (Int.ofNat 0) rfl
   have q848 := Oom.fuse_pos _ _ _ _ _ _ q847 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q845
   have q849 := Oom.fuse_left _ _ _ _ _ _ q63 q806 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q850 := Oom.fuse_cancel _ _ _ _ _ _ q849 q454 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q851 := Oom.fuse_both _ _ _ _ _ _ q850 Oom.dotU (Int.ofNat 0) (Int.negSucc 117) (Int.ofNat 118) (@Eq.refl ℤ (Int.ofNat 118))
   have q852 := Oom.fuse_neg _ _ _ _ _ _ q851 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q848
   have q853 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q808 q852)
   have q854 := Oom.fuse_pos _ _ _ _ _ _ q804 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q853
   have q855 := Oom.fuse_left _ _ _ _ _ _ q72 q454 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q856 := Oom.fuse_cancel _ _ _ _ _ _ q855 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q857 := Oom.fuse_both _ _ _ _ _ _ q856 Oom.dotU (Int.negSucc 14) (Int.ofNat 0) (Int.negSucc 14) rfl
   have q858 := Oom.fuse_pos _ _ _ _ _ _ q857 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q854 q681
   have q859 := Oom.fuse_neg _ _ _ _ _ _ q801 rfl rfl rfl false false q858
   have q860 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin q3))
   let q862 := Oom.L (Nat.clog 2 c.r0 * shield 20000)
   have q865 := fun (q861 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q862 (Oom.dot (Int.ofNat 1) (Oom.L (shield 20000)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 c.r0)) Oom.dotZ))))) (q863 : Oom.Miss false
     (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q862 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q862 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q861) q863
   have q866 := Oom.fuse_left _ _ _ _ _ _ q798 (Oom.L (Nat.clog 2 c.r0)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q867 := Oom.fuse_left _ _ _ _ _ _ q866 (Oom.L (shield 20000)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q868 := Oom.fuse_cancel _ _ _ _ _ _ q867 q862 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q869 := Oom.fuse_both _ _ _ _ _ _ q868 Oom.dotU (Int.ofNat 0) (Int.ofNat 15) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
   have q870 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.r0_eq c))
   have q871 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.R0))
   have q872 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (2 ^ c.R0))) q775) :) q871
   have q873 := Oom.fuse_cancel _ _ _ _ _ _ q72 q454 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q874 := Oom.fuse_cancel _ _ _ _ _ _ q873 (Oom.L (Nat.clog 2 (2 ^ c.R0)) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q875 := Oom.fuse_both _ _ _ _ _ _ q874 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q876 := Oom.fuse_pos _ _ _ _ _ _ q875 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q872
   have q877 := Oom.fuse_left _ _ _ _ _ _ q798 (Oom.L (Nat.clog 2 (2 ^ c.R0)) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q878 := Oom.fuse_cancel _ _ _ _ _ _ q877 (Oom.L (Nat.clog 2 c.r0)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q879 := Oom.fuse_both _ _ _ _ _ _ q878 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q880 := Oom.fuse_neg _ _ _ _ _ _ q879 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q876
   have q881 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 c.r0)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (2 ^ c.R0))) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ q870) q880
   have q882 := Oom.fuse_cancel _ _ _ _ _ _ q873 (Oom.L (Nat.clog 2 c.r0)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q883 := Oom.fuse_both _ _ _ _ _ _ q882 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q884 := Oom.fuse_pos _ _ _ _ _ _ q883 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q881)
   have q885 := Oom.fuse_left _ _ _ _ _ _ q855 (Oom.L (Nat.clog 2 c.r0)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q886 := Oom.fuse_cancel _ _ _ _ _ _ q885 (Oom.L (shield 20000)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q887 := Oom.fuse_both _ _ _ _ _ _ q886 Oom.dotU (Int.negSucc 14) (Int.ofNat 15) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q888 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (shield 20000)) Oom.dotZ)) (Oom.Laws.L_num_up _ _ (shield_eq 20000) 15 rfl)
   have q889 := Oom.fuse_pos _ _ _ _ _ _ q887 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q884 q888
   have q890 := Oom.fuse_neg _ _ _ _ _ _ q869 rfl rfl rfl false false q889
   have q891 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 134)
   have q892 := Oom.fuse_cancel _ _ _ _ _ _ q891 q454 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q893 := Oom.fuse_both _ _ _ _ _ _ q892 Oom.dotU (Int.negSucc 15) (Int.negSucc 117) (Int.negSucc 0) rfl
   have q894 := Oom.fuse_pos _ _ _ _ _ _ q893 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q853
   have q895 := Oom.fuse_cancel _ _ _ _ _ _ q798 q862 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q896 := Oom.fuse_both _ _ _ _ _ _ q895 Oom.dotU (Int.negSucc 0) (Int.ofNat 15) (Int.negSucc 15) rfl
   have q897 := Oom.fuse_neg _ _ _ _ _ _ q896 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q894
   have q898 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q865 q890 q897)
   have q899 := Oom.fuse_cancel _ _ _ _ _ _ q873 q862 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q900 := Oom.fuse_both _ _ _ _ _ _ q899 Oom.dotU (Int.negSucc 14) (Int.ofNat 15) (Int.ofNat 0) rfl
   have q901 := Oom.fuse_pos _ _ _ _ _ _ q900 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q898
   have q902 := Oom.fuse_left _ _ _ _ _ _ q798 q862 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q903 := Oom.L (Nat.clog 2 (c.r0 ^ shield 20000))
   have q904 := Oom.fuse_cancel _ _ _ _ _ _ q902 q903 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q905 := Oom.fuse_both _ _ _ _ _ _ q904 Oom.dotU (Int.ofNat 0) (Int.ofNat 15) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
   have q906 := Oom.fuse_neg _ _ _ _ _ _ q905 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q901
   have q907 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q903 (Oom.dot (Int.ofNat 1) q862 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.C.pow _ _)) q906
   have q908 := Oom.fuse_cancel _ _ _ _ _ _ q873 q903 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q909 := Oom.fuse_both _ _ _ _ _ _ q908 Oom.dotU (Int.negSucc 14) (Int.ofNat 15) (Int.ofNat 0) rfl
   have q910 := Oom.fuse_pos _ _ _ _ _ _ q909 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q907)
   have q911 := Oom.fuse_left _ _ _ _ _ _ q798 q903 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q912 := Oom.fuse_cancel _ _ _ _ _ _ q911 (Oom.L (Nat.clog 2 q3)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q913 := Oom.fuse_both _ _ _ _ _ _ q912 Oom.dotU (Int.ofNat 0) (Int.ofNat 15) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
   have q914 := Oom.fuse_neg _ _ _ _ _ _ q913 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q910
   have q915 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 q3)) (Oom.dot (Int.ofNat 1) q903 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.Push.cLog q3 _ q578)) q914
   have q916 := Oom.fuse_cancel _ _ _ _ _ _ q873 (Oom.L (Nat.clog 2 q3)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q917 := Oom.fuse_both _ _ _ _ _ _ q916 Oom.dotU (Int.negSucc 14) (Int.ofNat 15) (Int.ofNat 0) rfl
   have q918 := Oom.fuse_pos _ _ _ _ _ _ q917 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q915)
   have q919 := Oom.fuse_left _ _ _ _ _ _ q798 (Oom.L (Nat.clog 2 q3)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q920 := Oom.fuse_cancel _ _ _ _ _ _ q919 (Oom.L (width (Fin q3))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q921 := Oom.fuse_both _ _ _ _ _ _ q920 Oom.dotU (Int.ofNat 0) (Int.ofNat 15) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
   have q922 := Oom.fuse_neg _ _ _ _ _ _ q921 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q918
   let q923 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 q3)) Oom.dotZ
   have q924 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width (Fin q3))) q923))) _ q860 q922
   have q925 := Oom.fuse_cancel _ _ _ _ _ _ q873 (Oom.L (width (Fin q3))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q926 := Oom.fuse_both _ _ _ _ _ _ q925 Oom.dotU (Int.negSucc 14) (Int.ofNat 15) (Int.ofNat 0) rfl
   have q927 := Oom.fuse_pos _ _ _ _ _ _ q926 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q924)
   have q928 := Oom.fuse_left _ _ _ _ _ _ q798 (Oom.L (width (Fin q3))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q929 := Oom.fuse_cancel _ _ _ _ _ _ q928 q774 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q930 := Oom.fuse_both _ _ _ _ _ _ q929 Oom.dotU (Int.ofNat 1) (Int.ofNat 16) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
   have q931 := Oom.fuse_neg _ _ _ _ _ _ q930 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q927
   have q932 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q774 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q774
     (Oom.dot (Int.ofNat 1) (Oom.L (width (Fin q3))) Oom.dotZ)))) _ q797 q859 q931
   let q934 := Oom.L (width (Fin f.b))
   let q935 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q934 q395)
   have q945 := Oom.fuse_cancel _ _ _ _ _ _ q787 q364 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q946 := Oom.fuse_left _ _ _ _ _ _ q945 q480 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q947 := Oom.fuse_cancel _ _ _ _ _ _ q946 q934 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q948 := Oom.fuse_both _ _ _ _ _ _ q947 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q953 := fun (q933 : Oom.Miss false q935 → False) (q936 : Oom.Miss true q297 → Oom.Miss true q369 → Oom.Miss true q483 → Oom.Miss true q484 → Oom.Miss true q485 → Oom.Miss true q779 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU
     (Oom.dot (Int.ofNat 1) q934 q778)) → False) (q937 : Oom.Miss true q297) (q938 : Oom.Miss true q369) (q939 : Oom.Miss true q483) (q940 : Oom.Miss true q484) (q941 : Oom.Miss true q485) (q942 : Oom.Miss true q779) =>
     have q949 := (Oom.weaken true true (Int.ofNat 3) (Int.ofNat 4) (Oom.dot (Int.ofNat 1) q480 q367) rfl q941 :); have q951 := (fun (q944 : Oom.Holds false q935) => have q950 := (Oom.fuse_pos _ _ _ _ _ _ q948 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q949 q944 :); (q936 q937 q938 q939 q940 q941 q942 q950 :) :); (Oom.pivot _ _ (fun (q943 : Oom.Miss false q935) => q933 q943) q951 :)
   have q954 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin f.b))
   have q955 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (@Focus.b_eq c f))
   have q956 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two f.d))
   have q957 := Oom.fuse_left _ _ _ _ _ _ q441 q423 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q958 := Oom.fuse_cancel _ _ _ _ _ _ q957 (Oom.L (Nat.clog 2 (2 ^ f.d)) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q959 := Oom.fuse_both _ _ _ _ _ _ q958 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q960 := Oom.fuse_cancel _ _ _ _ _ _ q445 q423 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q961 := Oom.fuse_both _ _ _ _ _ _ q960 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q962 := Oom.fuse_pos _ _ _ _ _ _ q961 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q451)
   have q963 := Oom.fuse_neg _ _ _ _ _ _ q959 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q962
   have q964 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (2 ^ f.d))) (Oom.dot (Int.ofNat 1) q423 Oom.dotZ))) :) _ q956 q963
   have q965 := Oom.fuse_cancel _ _ _ _ _ _ q445 (Oom.L (Nat.clog 2 (2 ^ f.d)) :) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q966 := Oom.fuse_both _ _ _ _ _ _ q965 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q967 := Oom.fuse_pos _ _ _ _ _ _ q966 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q964)
   have q968 := Oom.fuse_left _ _ _ _ _ _ q441 (Oom.L (Nat.clog 2 (2 ^ f.d)) :) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q969 := Oom.fuse_cancel _ _ _ _ _ _ q968 (Oom.L (Nat.clog 2 f.b)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q970 := Oom.fuse_both _ _ _ _ _ _ q969 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q971 := Oom.fuse_neg _ _ _ _ _ _ q970 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q967
   have q972 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 f.b)) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (2 ^ f.d))) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ q955) q971
   have q973 := Oom.fuse_cancel _ _ _ _ _ _ q445 (Oom.L (Nat.clog 2 f.b)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q974 := Oom.fuse_both _ _ _ _ _ _ q973 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q975 := Oom.fuse_pos _ _ _ _ _ _ q974 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q972)
   have q976 := Oom.fuse_left _ _ _ _ _ _ q441 (Oom.L (Nat.clog 2 f.b)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q977 := Oom.fuse_cancel _ _ _ _ _ _ q976 q934 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q978 := Oom.fuse_both _ _ _ _ _ _ q977 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q979 := Oom.fuse_neg _ _ _ _ _ _ q978 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q975
   let q980 := Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 f.b)) Oom.dotZ
   have q981 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q934 q980))) _ q954 q979
   let q983 := q773 + width (Fin f.b)
   let q984 := Oom.L q983
   let q985 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q984 q778)
   have q997 := Oom.fuse_right _ _ _ _ _ _ q72 (Oom.V q28) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q998 := Oom.fuse_right _ _ _ _ _ _ q997 q44 (Int.negSucc 9999999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999) rfl
   have q999 := Oom.fuse_right _ _ _ _ _ _ q998 q96 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1000 := Oom.fuse_right _ _ _ _ _ _ q999 q364 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1001 := Oom.fuse_right _ _ _ _ _ _ q1000 q480 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1002 := Oom.fuse_left _ _ _ _ _ _ q1001 q774 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1003 := Oom.fuse_cancel _ _ _ _ _ _ q1002 q984 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1004 := Oom.fuse_both _ _ _ _ _ _ q1003 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) rfl
   have q1006 := Oom.fuse_left _ _ _ _ _ _ q1001 q934 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1007 := Oom.fuse_cancel _ _ _ _ _ _ q1006 q984 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1008 := Oom.fuse_both _ _ _ _ _ _ q1007 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q1011 := fun (q982 : Oom.Miss true q297 → Oom.Miss true q369 → Oom.Miss true q483 → Oom.Miss true q985 → Oom.Miss true q484 → Oom.Miss true q485 → False) (q986 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q984 (Oom.dot (Int.ofNat 1) q774 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q984 (Oom.dot (Int.ofNat 1) q934 Oom.dotZ))) → False) (q987 : Oom.Miss true q297)
     (q988 : Oom.Miss true q369) (q989 : Oom.Miss true q483) (q990 : Oom.Miss true q484) (q991 : Oom.Miss true q485) (q992 : Oom.Miss true q779) (q993 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q934 q778))) =>
     have q995 := (fun (q994 : Oom.Miss true q985) => q982 q987 q988 q989 q994 q990 q991 :); have q1010 := (fun (q996 : Oom.Holds true q985) => have q1005 := (Oom.fuse_pos _ _ _ _ _ _ q1004 rfl rfl rfl false _ q992 q996 :);
     have q1009 := (Oom.fuse_pos _ _ _ _ _ _ q1008 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q993 q996 :); (q986 q1005 q1009 :) :); (Oom.pivot _ _ q995 q1010 :)
   let q1013 := Oom.L (Nat.clog 2 q474)
   let q1014 := Oom.dot (Int.ofNat 15) Oom.dotU (Oom.dot (Int.negSucc 0) q1013 q775)
   let q1016 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q1013 q778)
   have q1026 := Oom.fuse_cancel _ _ _ _ _ _ q790 q1013 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1027 := Oom.fuse_both _ _ _ _ _ _ q1026 Oom.dotU (Int.ofNat 4) (Int.ofNat 15) (Int.ofNat 19) (@Eq.refl ℤ (Int.ofNat 19))
   have q1030 := fun (q1012 : Oom.Miss false q1014 → False) (q1015 : Oom.Miss true q297 → Oom.Miss true q369 → Oom.Miss true q483 → Oom.Miss true q985 → Oom.Miss true q1016 → Oom.Miss true q485 → False) (q1017 : Oom.Miss true q297)
     (q1018 : Oom.Miss true q369) (q1019 : Oom.Miss true q483) (q1020 : Oom.Miss true q985) (q1021 : Oom.Miss true q484) (q1022 : Oom.Miss true q485) => have q1024 := (fun (q1023 : Oom.Miss false q1014) => q1012 q1023 :); have q1029 := (fun
     (q1025 : Oom.Holds false q1014) => have q1028 := (Oom.fuse_pos _ _ _ _ _ _ q1027 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1021 q1025 :); (q1015 q1017 q1018 q1019 q1020 q1028 q1022 :) :);
     (Oom.pivot _ _ q1024 q1029 :)
   have q1031 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (Nat.card_fin q3))
   have q1032 := Oom.fuse_cancel _ _ _ _ _ _ q919 q1013 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1033 := Oom.fuse_both _ _ _ _ _ _ q1032 Oom.dotU (Int.ofNat 0) (Int.ofNat 15) (Int.negSucc 14) (@Eq.refl ℤ (Int.negSucc 14))
   have q1034 := Oom.fuse_neg _ _ _ _ _ _ q1033 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q918
   have q1035 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1013 q923))) _ (Oom.Laws.L_leRow _ _ q1031) q1034
   let q1037 := Oom.L (Nat.clog 2 q685)
   let q1038 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1037 q395)
   have q1051 := fun (q1036 : Oom.Miss false q1038 → False) (q1039 : Oom.Miss true q297 → Oom.Miss true q369 → Oom.Miss true q483 → Oom.Miss true q985 → Oom.Miss true q1016 → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot
     (Int.ofNat 1) q1037 q778)) → False) (q1040 : Oom.Miss true q297) (q1041 : Oom.Miss true q369) (q1042 : Oom.Miss true q483) (q1043 : Oom.Miss true q985) (q1044 : Oom.Miss true q1016) (q1045 : Oom.Miss true q485) => have q1047 := (fun
     (q1046 : Oom.Miss false q1038) => q1036 q1046 :); have q1050 := (fun (q1048 : Oom.Holds false q1038) => q1039 q1040 q1041 q1042 q1043 q1044 (@Oom.fuse_pos _ _ _ _ q1038 q485 (@Oom.fuse_both _ _ _ _ _ _
     (@Oom.fuse_cancel _ _ _ q778 q395 _ q946 q1037 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1045 q1048) :); (Oom.pivot _ _ q1047 q1050 :)
   have q1052 := Oom.Push.cLog _ _ (Oom.eq_le _ _ (Nat.card_fin f.b))
   have q1053 := Oom.fuse_cancel _ _ _ _ _ _ q976 q1037 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1054 := Oom.fuse_both _ _ _ _ _ _ q1053 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1055 := Oom.fuse_neg _ _ _ _ _ _ q1054 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q975
   have q1056 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1037 q980))) _ (Oom.Laws.L_leRow _ _ q1052) q1055
   let q1058 := Oom.L (Nat.clog 2 q474 + Nat.clog 2 q685)
   let q1059 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1058 q778)
   have q1070 := Oom.fuse_left _ _ _ _ _ _ q1001 q1013 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1071 := Oom.fuse_cancel _ _ _ _ _ _ q1070 q1058 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1072 := Oom.fuse_both _ _ _ _ _ _ q1071 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q1074 := Oom.fuse_left _ _ _ _ _ _ q1001 q1037 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1075 := Oom.fuse_cancel _ _ _ _ _ _ q1074 q1058 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1076 := Oom.fuse_both _ _ _ _ _ _ q1075 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
   have q1079 := fun (q1057 : Oom.Miss true q297 → Oom.Miss true q369 → Oom.Miss true q483 → Oom.Miss true q1059 → Oom.Miss true q985 → False) (q1060 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1058 (Oom.dot
     (Int.ofNat 1) q1013 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1058 (Oom.dot (Int.ofNat 1) q1037 Oom.dotZ))) → False) (q1061 : Oom.Miss true q297) (q1062 : Oom.Miss true q369)
     (q1063 : Oom.Miss true q483) (q1064 : Oom.Miss true q985) (q1065 : Oom.Miss true q1016) (q1066 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) q1037 q778))) => have q1068 := (fun (q1067 : Oom.Miss true q1059) =>
     q1057 q1061 q1062 q1063 q1067 q1064 :); have q1078 := (fun (q1069 : Oom.Holds true q1059) => have q1073 := (Oom.fuse_pos _ _ _ _ _ _ q1072 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1065 q1069 :);
     have q1077 := (Oom.fuse_pos _ _ _ _ _ _ q1076 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1066 q1069 :); (q1060 q1073 q1077 :) :); (Oom.pivot _ _ q1068 q1078 :)
   let q1081 := Nat.clog 2 q477
   let q1082 := Oom.L q1081
   let q1083 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1082 (Oom.dot (Int.ofNat 1) q1058 Oom.dotZ))
   let q1085 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1082 q778)
   have q1094 := Oom.fuse_left _ _ _ _ _ _ q788 q480 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1095 := Oom.fuse_right _ _ _ _ _ _ q1094 q1058 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1096 := Oom.fuse_cancel _ _ _ _ _ _ q1095 q1082 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1097 := Oom.fuse_both _ _ _ _ _ _ q1096 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q1100 := fun (q1080 : Oom.Miss false q1083 → False) (q1084 : Oom.Miss true q297 → Oom.Miss true q369 → Oom.Miss true q483 → Oom.Miss true q1085 → Oom.Miss true q985 → False) (q1086 : Oom.Miss true q297) (q1087 : Oom.Miss true q369)
     (q1088 : Oom.Miss true q483) (q1089 : Oom.Miss true q1059) (q1090 : Oom.Miss true q985) => have q1092 := (fun (q1091 : Oom.Miss false q1083) => q1080 q1091 :); have q1099 := (fun (q1093 : Oom.Holds false q1083) =>
     have q1098 := (Oom.fuse_pos _ _ _ _ _ _ q1097 rfl rfl rfl true _ q1089 q1093 :); (q1084 q1086 q1087 q1088 q1098 q1090 :) :); (Oom.pivot _ _ q1092 q1099 :)
   have q1101 := Oom.Laws.L_leRow _ _ (@Oom.Push.cLog q477 _ (@Oom.eq_le q477 _ (@Nat.card_prod _ _)))
   have q1102 := Oom.fuse_right _ _ _ _ _ _ q63 q1058 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1103 := Oom.fuse_left _ _ _ _ _ _ q1102 (Oom.L (Nat.clog 2 (q474 * q685))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1104 := Oom.fuse_cancel _ _ _ _ _ _ q1103 q1082 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1105 := Oom.fuse_both _ _ _ _ _ _ q1104 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1106 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1058 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1107 := Oom.fuse_cancel _ _ _ _ _ _ q1106 (Oom.L (Nat.clog 2 (q474 * q685))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1108 := Oom.fuse_both _ _ _ _ _ _ q1107 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1109 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 (q474 * q685))) (Oom.dot (Int.ofNat 1) q1058 Oom.dotZ))) (@Oom.Laws.L_leRow _ _ (@Oom.C.mul q474 q685))
   have q1110 := Oom.fuse_pos _ _ _ _ _ _ q1108 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1109
   have q1111 := Oom.fuse_neg _ _ _ _ _ _ q1105 rfl rfl rfl false false q1110
   have q1112 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1082 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 (q474 * q685))) Oom.dotZ)))) _ q1101 q1111
   let q1114 := q983 + q1081
   let q1115 := Oom.L q1114
   let q1116 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1115 q778)
   have q1126 := Oom.fuse_left _ _ _ _ _ _ q1001 q984 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1127 := Oom.fuse_cancel _ _ _ _ _ _ q1126 q1115 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1128 := Oom.fuse_both _ _ _ _ _ _ q1127 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1130 := Oom.fuse_left _ _ _ _ _ _ q1001 q1082 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1131 := Oom.fuse_cancel _ _ _ _ _ _ q1130 q1115 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1132 := Oom.fuse_both _ _ _ _ _ _ q1131 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1136 := fun (q1113 : Oom.Miss true q297 → Oom.Miss true q369 → Oom.Miss true q483 → Oom.Miss true q1085 → Oom.Miss true q1116 → False) (q1117 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1115 (Oom.dot
     (Int.ofNat 1) q984 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1115 (Oom.dot (Int.ofNat 1) q1082 Oom.dotZ))) → False) (q1118 : Oom.Miss true q297) (q1119 : Oom.Miss true q369)
     (q1120 : Oom.Miss true q483) (q1121 : Oom.Miss true q1085) (q1122 : Oom.Miss true q985) => have q1124 := (fun (q1123 : Oom.Miss true q1116) => q1113 q1118 q1119 q1120 q1121 q1123 :); have q1133 := (Oom.weaken true true (Int.ofNat 2)
     (Int.ofNat 3) (Oom.dot (Int.ofNat 1) q1082 q778) rfl q1121 :); have q1135 := (fun (q1125 : Oom.Holds true q1116) => have q1129 := (Oom.fuse_pos _ _ _ _ _ _ q1128 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q1122 q1125 :); have q1134 := (Oom.fuse_pos _ _ _ _ _ _ q1132 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1133 q1125 :); (q1117 q1129 q1134 :) :); (Oom.pivot _ _ q1124 q1135 :)
   let q1138 := Oom.L (q479 * q1114)
   let q1139 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1138 q368)
   let q1141 := Oom.dot (Int.ofNat 1) q480 Oom.dotZ
   have q1150 := Oom.fuse_left _ _ _ _ _ _ q1000 q480 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1151 := Oom.fuse_left _ _ _ _ _ _ q1150 q1115 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1152 := Oom.fuse_cancel _ _ _ _ _ _ q1151 q1138 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1153 := Oom.fuse_both _ _ _ _ _ _ q1152 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1156 := Oom.fuse_cancel _ _ _ _ _ _ q1000 q1138 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1157 := Oom.fuse_both _ _ _ _ _ _ q1156 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1160 := fun (q1137 : Oom.Miss true q1139 → Oom.Miss true q297 → Oom.Miss true q369 → Oom.Miss true q483 → Oom.Miss true q1085 → False) (q1140 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1138 (Oom.dot
     (Int.ofNat 1) q1115 q1141))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1138 Oom.dotZ)) → False) (q1142 : Oom.Miss true q297) (q1143 : Oom.Miss true q369) (q1144 : Oom.Miss true q483)
     (q1145 : Oom.Miss true q1085) (q1146 : Oom.Miss true q1116) => have q1148 := (fun (q1147 : Oom.Miss true q1139) => q1137 q1147 q1142 q1143 q1144 q1145 :); have q1155 := (Oom.weaken true true (Int.ofNat 0)
     (Int.ofNat 1) q368 rfl q1143 :); have q1159 := (fun (q1149 : Oom.Holds true q1139) => have q1154 := (Oom.fuse_pos _ _ _ _ _ _ q1153 rfl rfl rfl false _ q1146 q1149 :); have q1158 := (Oom.fuse_pos _ _ _ _ _ _ q1157 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1155 q1149 :); (q1140 q1154 q1158 :) :); (Oom.pivot _ _ q1148 q1159 :)
   let q1162 := Oom.L q9
   let q1163 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1162 (Oom.dot (Int.ofNat 1) q1138 Oom.dotZ))
   let q1165 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1162 q368)
   have q1174 := Oom.fuse_right _ _ _ _ _ _ q788 q1138 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1175 := Oom.fuse_cancel _ _ _ _ _ _ q1174 q1162 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1176 := Oom.fuse_both _ _ _ _ _ _ q1175 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1179 := fun (q1161 : Oom.Miss false q1163 → False) (q1164 : Oom.Miss true q1165 → Oom.Miss true q297 → Oom.Miss true q369 → Oom.Miss true q483 → Oom.Miss true q1085 → False) (q1166 : Oom.Miss true q1139)
     (q1167 : Oom.Miss true q297) (q1168 : Oom.Miss true q369) (q1169 : Oom.Miss true q483) (q1170 : Oom.Miss true q1085) => have q1172 := (fun (q1171 : Oom.Miss false q1163) => q1161 q1171 :); have q1178 := (fun
     (q1173 : Oom.Holds false q1163) => have q1177 := (Oom.fuse_pos _ _ _ _ _ _ q1176 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1166 q1173 :); (q1164 q1177 q1167 q1168 q1169 q1170 :) :);
     (Oom.pivot _ _ q1172 q1178 :)
   have q1180 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q9))
   have q1181 := Oom.fuse_right _ _ _ _ _ _ q63 q1138 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1182 := Oom.fuse_left _ _ _ _ _ _ q1181 (Oom.L q8) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1183 := Oom.fuse_cancel _ _ _ _ _ _ q1182 q1162 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1184 := Oom.fuse_both _ _ _ _ _ _ q1183 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1185 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1138 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1186 := Oom.fuse_cancel _ _ _ _ _ _ q1185 (Oom.L q8) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1187 := Oom.fuse_both _ _ _ _ _ _ q1186 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1188 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q8) (Oom.dot (Int.ofNat 1) q1138 Oom.dotZ))) (@Oom.Laws.L_leRow q8 _ (@Oom.eq_le q8 _ rfl))
   have q1189 := Oom.fuse_pos _ _ _ _ _ _ q1187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1188
   have q1190 := Oom.fuse_neg _ _ _ _ _ _ q1184 rfl rfl rfl false false q1189
   have q1191 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q7))
   have q1192 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q6))
   have q1193 := @Eq.refl ℕ (@Finset.sum (Fin q3 × Fin f.b) ℕ _ (@Finset.univ (Fin q3 × Fin f.b) (Fintype.ofFinite (Fin q3 × Fin f.b))) (fun i => 0))
   have q1194 := @Eq.refl ℕ (q477 * peak fun (i : Fin q3 × Fin f.b) => OfNat.ofNat (nat_lit 0))
   have q1195 := And.right (And.right (Oom.Laws.L_mulRow_up _ _ _ q1194))
   have q1197 := peak_le (fun (q1196 : Fin q3 × Fin f.b) => Nat.le_refl 0)
   have q1198 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1199 := Oom.fuse_cancel _ _ _ _ _ _ q1198 (Oom.L (peak fun (i : Fin q3 × Fin f.b) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1200 := Oom.fuse_both _ _ _ _ _ _ q1199 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1201 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1202 := Oom.fuse_both _ _ _ _ _ _ q1201 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1203 := Oom.fuse_pos _ _ _ _ _ _ q1202 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q1204 := Oom.fuse_neg _ _ _ _ _ _ q1200 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1203
   have q1205 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : Fin q3 × Fin f.b) => OfNat.ofNat (nat_lit 0))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L
     (OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1197) q1204
   have q1206 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L (peak fun (i : Fin q3 × Fin f.b) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1207 := Oom.fuse_both _ _ _ _ _ _ q1206 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1208 := Oom.fuse_pos _ _ _ _ _ _ q1207 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1205)
   let q1209 := Oom.L (q477 * peak fun (i : Fin q3 × Fin f.b) => OfNat.ofNat (nat_lit 0))
   let q1210 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1209 Oom.dotZ)
   have q1211 := Oom.FM.Forward.constImp (Oom.Miss false q1210) _ q1208
   have q1212 := Oom.FM.Forward.lift2 (Oom.Miss false q1210) _ _ q1195 (@Oom.FM.Forward.trivialImp _) q1211
   have q1213 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1209 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1214 := Oom.fuse_both _ _ _ _ _ _ q1213 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1215 := Oom.fuse_pos _ _ _ _ _ _ q1214 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1212)
   have q1216 := Oom.fuse_left _ _ _ _ _ _ q63 q1209 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1217 := Oom.fuse_cancel _ _ _ _ _ _ q1216 (@Oom.L (@Finset.sum (Fin q3 × Fin f.b) ℕ _ (@Finset.univ (Fin q3 × Fin f.b) (Fintype.ofFinite (Fin q3 × Fin f.b))) (fun i => 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1218 := Oom.fuse_both _ _ _ _ _ _ q1217 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1219 := Oom.fuse_neg _ _ _ _ _ _ q1218 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1215
   have q1220 := @Oom.sum_bound (Fin q3 × Fin f.b) (Fintype.ofFinite (Fin q3 × Fin f.b)) (fun i => 0)
   have q1221 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Fin q3 × Fin f.b) ℕ _ (@Finset.univ (Fin q3 × Fin f.b) (Fintype.ofFinite (Fin q3 × Fin f.b))) (fun i =>
     0))) (Oom.dot (Int.ofNat 1) q1209 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1220) q1219
   have q1222 := Oom.fuse_cancel _ _ _ _ _ _ q72 (@Oom.L (@Finset.sum (Fin q3 × Fin f.b) ℕ _ (@Finset.univ (Fin q3 × Fin f.b) (Fintype.ofFinite (Fin q3 × Fin f.b))) (fun i => 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1223 := Oom.fuse_both _ _ _ _ _ _ q1222 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1224 := Oom.fuse_pos _ _ _ _ _ _ q1223 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1221)
   have q1225 := Oom.fuse_left _ _ _ _ _ _ q63 (@Oom.L (@Finset.sum (Fin q3 × Fin f.b) ℕ _ (@Finset.univ (Fin q3 × Fin f.b) (Fintype.ofFinite (Fin q3 × Fin f.b))) (fun i => 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1226 := Oom.fuse_cancel _ _ _ _ _ _ q1225 (Oom.L q5) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1227 := Oom.fuse_both _ _ _ _ _ _ q1226 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1228 := Oom.fuse_neg _ _ _ _ _ _ q1227 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1224
   have q1229 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L q5) (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum (Fin q3 × Fin f.b) ℕ _ (@Finset.univ (Fin q3 × Fin f.b)
     (Fintype.ofFinite (Fin q3 × Fin f.b))) (fun i => 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le q5 _ q1193)) q1228
   have q1230 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L q5) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1231 := Oom.fuse_both _ _ _ _ _ _ q1230 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1232 := Oom.fuse_pos _ _ _ _ _ _ q1231 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1229)
   have q1233 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.L q5) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1234 := Oom.L q6
   have q1235 := Oom.fuse_cancel _ _ _ _ _ _ q1233 q1234 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1236 := Oom.fuse_both _ _ _ _ _ _ q1235 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1237 := Oom.fuse_neg _ _ _ _ _ _ q1236 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1232
   have q1238 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1234 (Oom.dot (Int.ofNat 1) (Oom.L q5) Oom.dotZ)))) _ _ (And.right q1192) q1237 (@Oom.FM.Forward.constImp _ _
     (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ q1230 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl)
     (Oom.FM.Forward.toHolds _ _ q1229)))
   have q1239 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1234 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1240 := Oom.fuse_both _ _ _ _ _ _ q1239 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1241 := Oom.fuse_pos _ _ _ _ _ _ q1240 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1238)
   have q1242 := Oom.fuse_left _ _ _ _ _ _ q63 q1234 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1243 := Oom.L q7
   have q1244 := Oom.fuse_cancel _ _ _ _ _ _ q1242 q1243 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1245 := Oom.fuse_both _ _ _ _ _ _ q1244 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1246 := Oom.fuse_neg _ _ _ _ _ _ q1245 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1241
   have q1247 := Oom.fuse_both _ _ _ _ _ _ q1201 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1248 := Oom.fuse_pos _ _ _ _ _ _ q1247 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
   have q1249 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1243 Oom.dotZ))) _ q1248
   have q1250 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1243 (Oom.dot (Int.ofNat 1) q1234 Oom.dotZ)))) _ _ (And.right q1191) q1246 q1249
   have q1251 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1243 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1252 := Oom.fuse_both _ _ _ _ _ _ q1251 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1253 := Oom.fuse_pos _ _ _ _ _ _ q1252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1250)
   have q1254 := Oom.FM.Forward.constImp (Oom.Miss false q1163) _ q1253
   have q1255 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1162 (Oom.dot (Int.ofNat 1) (Oom.L q8) Oom.dotZ)))) _ _ (And.right q1180) q1190 q1254
   let q1257 := width (Fin f.w → Bool)
   let q1258 := q773 + q1257
   let q1259 := Oom.L q1258
   let q1260 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1259 (Oom.dot (Int.ofNat 1) q364 (Oom.dot (Int.ofNat 104) q96 Oom.dotZ)))
   have q1270 := Oom.fuse_cancel _ _ _ _ _ _ q378 q96 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1271 := Oom.fuse_cancel _ _ _ _ _ _ q1270 q364 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1272 := Oom.fuse_left _ _ _ _ _ _ q1271 q480 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1273 := Oom.fuse_cancel _ _ _ _ _ _ q1272 q1259 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1274 := Oom.fuse_both _ _ _ _ _ _ q1273 Oom.dotU (Int.ofNat 3) (Int.ofNat 1) (Int.ofNat 4) rfl
   have q1277 := fun (q1256 : Oom.Miss false q1260 → False) (q1261 : Oom.Miss true q1165 → Oom.Miss true q297 → Oom.Miss true q369 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
     (Int.ofNat 1) q1259 q778)) → Oom.Miss true q1085 → False) (q1262 : Oom.Miss true q1165) (q1263 : Oom.Miss true q297) (q1264 : Oom.Miss true q369) (q1265 : Oom.Miss true q483) (q1266 : Oom.Miss true q1085) => have q1268 := (fun
     (q1267 : Oom.Miss false q1260) => q1256 q1267 :); have q1276 := (fun (q1269 : Oom.Holds false q1260) => have q1275 := (Oom.fuse_pos _ _ _ _ _ _ q1274 rfl rfl rfl true _ q1265 q1269 :); (q1261 q1262 q1263 q1264 q1275 q1266 :) :);
     (Oom.pivot _ _ q1268 q1276 :)
   have q1278 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1258))
   have q1279 := Oom.fuse_right _ _ _ _ _ _ q63 q96 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q1280 := Oom.fuse_right _ _ _ _ _ _ q1279 q364 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1281 := Oom.fuse_left _ _ _ _ _ _ q1280 q774 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1282 := Oom.fuse_cancel _ _ _ _ _ _ q1281 q1259 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1283 := Oom.fuse_both _ _ _ _ _ _ q1282 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q1284 := Oom.fuse_left _ _ _ _ _ _ q72 q96 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1285 := Oom.fuse_left _ _ _ _ _ _ q1284 q364 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1286 := Oom.fuse_right _ _ _ _ _ _ q1285 q454 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1287 := Oom.fuse_cancel _ _ _ _ _ _ q1286 q774 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1288 := Oom.fuse_both _ _ _ _ _ _ q1287 Oom.dotU (Int.ofNat 0) (Int.ofNat 16) (Int.ofNat 16) rfl
   have q1289 := Oom.fuse_right _ _ _ _ _ _ q72 q44 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1290 := Oom.fuse_left _ _ _ _ _ _ q1289 q96 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1291 := Oom.fuse_left _ _ _ _ _ _ q1290 q364 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1292 := Oom.fuse_cancel _ _ _ _ _ _ q1291 q454 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1293 := Oom.fuse_both _ _ _ _ _ _ q1292 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) rfl
   have q1294 := Oom.fuse_left _ _ _ _ _ _ q72 q44 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1295 := Oom.fuse_left _ _ _ _ _ _ q1294 q96 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1296 := Oom.fuse_cancel _ _ _ _ _ _ q1295 q364 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1297 := Oom.fuse_both _ _ _ _ _ _ q1296 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
   have q1298 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 103999999999999999999999999999999999999999999999999999998999999999999999999999999999999999984)
   have q1299 := Oom.fuse_cancel _ _ _ _ _ _ q1298 q44 (Int.negSucc 103999999999999999999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1300 := @Eq.refl ℤ (Int.negSucc 103999999999999999999999999999999999999999999999999999998999999999999999999999999999999999983)
   have q1301 := Oom.fuse_both _ _ _ _ _ _ q1299 Oom.dotU (Int.ofNat 16) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q1300
   have q1302 := Oom.fuse_pos _ _ _ _ _ _ q1301 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q573
   have q1303 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q115 q170)
   have q1304 := Oom.fuse_both _ _ _ _ _ _ q351 q44 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999998) rfl
   have q1305 := Oom.fuse_cancel _ _ _ _ _ _ q1304 q96 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1306 := Oom.fuse_both _ _ _ _ _ _ q1305 Oom.dotU (Int.ofNat 16) (Int.ofNat 0) (Int.ofNat 16) (@Eq.refl ℤ (Int.ofNat 16))
   have q1307 := Oom.fuse_pos _ _ _ _ _ _ q1306 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1302 q1303
   have q1308 := Oom.fuse_pos _ _ _ _ _ _ q1297 rfl rfl rfl true _ q1307 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor _))
   have q1309 := Oom.fuse_cancel _ _ _ _ _ _ q588 q454 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1310 := Oom.fuse_both _ _ _ _ _ _ q1309 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1311 := Oom.fuse_neg _ _ _ _ _ _ q1310 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q596
   have q1312 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q454 q598))) _ (Oom.Laws.L_leRow _ _ (Scale.R0_upper c)) q1311
   have q1313 := Oom.fuse_pos _ _ _ _ _ _ q1293 rfl rfl rfl true _ q1308 (Oom.FM.Forward.toHolds _ _ q1312)
   have q1314 := Oom.fuse_pos _ _ _ _ _ _ q1288 rfl rfl rfl true _ q1313 (Oom.FM.Forward.toHolds _ _ q932)
   have q1315 := Oom.fuse_neg _ _ _ _ _ _ q1283 rfl rfl rfl false false q1314
   have q1316 := Oom.fuse_cancel _ _ _ _ _ _ q72 q96 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1317 := Oom.fuse_cancel _ _ _ _ _ _ q1316 q364 (Int.negSucc 0) (Int.ofNat 1) rfl
   let q1318 := Oom.L q1257
   have q1319 := Oom.fuse_cancel _ _ _ _ _ _ q1317 q1318 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1320 := Oom.fuse_both _ _ _ _ _ _ q1319 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1322 := @width_pi _ _ _ (@Finite.of_fintype (Fin f.w) (Fin.fintype f.w)) (fun (q1321 : Fin f.w) => instFinitePinBool)
   have q1323 := @Finite.of_fintype (Fin f.w) (Fin.fintype f.w)
   have q1324 := @Eq.refl ℕ (@Finset.sum (Fin f.w) ℕ _ (@Finset.univ (Fin f.w) (Fintype.ofFinite (Fin f.w))) (fun i => width Bool))
   have q1325 := Oom.eq_le (tally fun (i : Fin f.w) => width Bool) _ q1324
   let q1327 := Oom.L (Nat.card (Fin f.w) * peak fun (i : Fin f.w) => width Bool)
   let q1328 := Oom.L (peak fun (i : Fin f.w) => width Bool)
   have q1331 := fun (q1326 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1327 (Oom.dot (Int.ofNat 1) q1328 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card (Fin f.w))) Oom.dotZ))))) (q1329 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1327 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1327 _ _ _ (@Oom.Order.step _ _ _ q1328 _ _ rfl) rfl) q1326) q1329
   have q1332 := Oom.fuse_left _ _ _ _ _ _ q1280 (Oom.L (Nat.card (Fin f.w))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1333 := Oom.fuse_left _ _ _ _ _ _ q1332 q1328 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1334 := Oom.fuse_cancel _ _ _ _ _ _ q1333 q1327 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1335 := Oom.fuse_both _ _ _ _ _ _ q1334 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1336 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin f.w))
   let q1338 := Oom.L (f.d * c.s ^ shield 104)
   let q1339 := Oom.L (c.s ^ shield 104)
   let q1341 := Oom.dot (Int.negSucc 0) q1338 Oom.dotZ
   have q1343 := fun (q1337 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1338 (Oom.dot (Int.ofNat 1) q1339 (Oom.dot (Int.ofNat 1) q423 Oom.dotZ))))) (q1340 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU q1341)) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1338 _ _ _ (@Oom.Order.step _ _ q423 q1339 _ _ rfl) rfl) q1337) q1340
   have q1344 := Oom.fuse_left _ _ _ _ _ _ q1280 q423 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1345 := Oom.fuse_left _ _ _ _ _ _ q1344 q1339 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1346 := Oom.fuse_cancel _ _ _ _ _ _ q1345 q1338 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1347 := Oom.fuse_both _ _ _ _ _ _ q1346 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1348 := Oom.fuse_left _ _ _ _ _ _ q1316 q364 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1349 := Oom.fuse_left _ _ _ _ _ _ q1348 q423 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1350 := Oom.fuse_cancel _ _ _ _ _ _ q1349 q1339 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1351 := Oom.fuse_both _ _ _ _ _ _ q1350 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1352 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ shield 104 :)) _ (shield_eq 104) (@Eq.refl Bool true)
   have q1353 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 104)
   have q1354 := Oom.fuse_right _ _ _ _ _ _ q1353 q96 (Int.ofNat 104) (Int.negSucc 0) rfl
   have q1355 := Oom.fuse_left _ _ _ _ _ _ q1354 q392 (Int.ofNat 104) (Int.ofNat 1) rfl
   have q1356 := Oom.fuse_cancel _ _ _ _ _ _ q1355 q1339 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1357 := Oom.fuse_both _ _ _ _ _ _ q1356 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1358 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
   have q1359 := Oom.fuse_right _ _ _ _ _ _ q63 q96 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1360 := Oom.fuse_left _ _ _ _ _ _ q1359 q408 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1361 := Oom.fuse_cancel _ _ _ _ _ _ q1360 q392 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1362 := Oom.fuse_both _ _ _ _ _ _ q1361 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1363 := Oom.fuse_cancel _ _ _ _ _ _ q72 q96 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1364 := Oom.fuse_cancel _ _ _ _ _ _ q1363 q408 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1365 := Oom.fuse_both _ _ _ _ _ _ q1364 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1366 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
   have q1367 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q408 (Oom.dot (Int.ofNat 1) q96 Oom.dotZ))) q1366
   have q1368 := Oom.fuse_pos _ _ _ _ _ _ q1365 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1367
   have q1369 := Oom.fuse_neg _ _ _ _ _ _ q1362 rfl rfl rfl false false q1368
   have q1370 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q392 (Oom.dot (Int.ofNat 1) q408 Oom.dotZ)))) _ q1358 q1369
   have q1371 := Oom.fuse_cancel _ _ _ _ _ _ q1363 q392 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1372 := Oom.fuse_both _ _ _ _ _ _ q1371 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1373 := Oom.fuse_pos _ _ _ _ _ _ q1372 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1370)
   have q1374 := Oom.fuse_neg _ _ _ _ _ _ q1357 rfl rfl rfl false false q1373
   have q1375 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q1376 := Oom.fuse_cancel _ _ _ _ _ _ q1375 q44 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1377 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q1378 := Oom.fuse_both _ _ _ _ _ _ q1376 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q1377
   have q1379 := Oom.fuse_pos _ _ _ _ _ _ q1378 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q573
   have q1380 := Oom.fuse_right _ _ _ _ _ _ q351 q44 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
   have q1381 := Oom.fuse_cancel _ _ _ _ _ _ q1380 q96 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1382 := Oom.fuse_both _ _ _ _ _ _ q1381 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1383 := Oom.fuse_pos _ _ _ _ _ _ q1382 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1379 q1303
   have q1384 := Oom.fuse_cancel _ _ _ _ _ _ q1279 q1339 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1385 := Oom.fuse_both _ _ _ _ _ _ q1384 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1386 := Oom.fuse_neg _ _ _ _ _ _ q1385 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1383
   let q1387 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1339 Oom.dotZ)
   have q1388 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1339 (Oom.dot (Int.ofNat 104) q392 Oom.dotZ)))) (Oom.Miss false q1387) _ q1352 q1374 q1386
   have q1389 := Oom.fuse_pos _ _ _ _ _ _ q1351 rfl rfl rfl true _ q962 (Oom.FM.Forward.toHolds _ _ q1388)
   have q1390 := Oom.fuse_neg _ _ _ _ _ _ q1347 rfl rfl rfl false false q1389
   have q1391 := Oom.fuse_cancel _ _ _ _ _ _ q1280 q1338 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1392 := Oom.fuse_both _ _ _ _ _ _ q1391 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1393 := Oom.fuse_cancel _ _ _ _ _ _ q1284 q364 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1394 := Oom.fuse_both _ _ _ _ _ _ q1393 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1395 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor f.bits)
   have q1396 := Oom.fuse_pos _ _ _ _ _ _ q1394 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1383 q1395
   have q1397 := Oom.fuse_neg _ _ _ _ _ _ q1392 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1396
   have q1398 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1343 q1390 q1397)
   have q1399 := Oom.fuse_cancel _ _ _ _ _ _ q1317 q1338 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1400 := Oom.fuse_both _ _ _ _ _ _ q1399 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1401 := Oom.fuse_pos _ _ _ _ _ _ q1400 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1398
   let q1402 := Oom.L f.w
   have q1403 := Oom.fuse_left _ _ _ _ _ _ q1280 q1338 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1404 := Oom.fuse_cancel _ _ _ _ _ _ q1403 q1402 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1405 := Oom.fuse_both _ _ _ _ _ _ q1404 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1406 := Oom.fuse_neg _ _ _ _ _ _ q1405 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1401
   have q1407 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1402 (Oom.dot (Int.ofNat 1) q1338 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Focus.w_eq c f))) q1406
   have q1408 := Oom.fuse_cancel _ _ _ _ _ _ q1317 q1402 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1409 := Oom.fuse_both _ _ _ _ _ _ q1408 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1410 := Oom.fuse_pos _ _ _ _ _ _ q1409 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1407)
   have q1411 := Oom.fuse_left _ _ _ _ _ _ q1280 q1402 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1412 := Oom.fuse_cancel _ _ _ _ _ _ q1411 (Oom.L (Nat.card (Fin f.w))) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1413 := Oom.fuse_both _ _ _ _ _ _ q1412 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1414 := Oom.fuse_neg _ _ _ _ _ _ q1413 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1410
   have q1415 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin f.w))) (Oom.dot (Int.ofNat 1) q1402 Oom.dotZ)))) _ q1336 q1414
   have q1416 := Oom.fuse_cancel _ _ _ _ _ _ q1317 (Oom.L (Nat.card (Fin f.w))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1417 := Oom.fuse_both _ _ _ _ _ _ q1416 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1418 := Oom.fuse_pos _ _ _ _ _ _ q1417 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1415)
   have q1420 := fun (q1419 : Fin f.w) => Nat.le_refl (width Bool)
   have q1421 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1422 := Oom.fuse_both _ _ _ _ _ _ q1421 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1423 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1424 := Oom.fuse_cancel _ _ _ _ _ _ q1423 (Oom.L (width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1425 := Oom.fuse_both _ _ _ _ _ _ q1424 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1426 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1427 := Oom.fuse_both _ _ _ _ _ _ q1426 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1428 := Oom.fuse_pos _ _ _ _ _ _ q1427 rfl rfl rfl true _ Oom.miss_zero q681
   have q1429 := Oom.fuse_neg _ _ _ _ _ _ q1425 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1428
   have q1430 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ width_bool)) q1429
   have q1431 := Oom.fuse_pos _ _ _ _ _ _ q1422 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1430)
   have q1432 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1433 := Oom.fuse_cancel _ _ _ _ _ _ q1432 q1328 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1434 := Oom.fuse_both _ _ _ _ _ _ q1433 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1435 := Oom.fuse_neg _ _ _ _ _ _ q1434 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1431
   have q1436 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1328 (Oom.dot (Int.ofNat 1) (Oom.L (width Bool)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q1420)) q1435
   have q1437 := Oom.fuse_left _ _ _ _ _ _ q1285 (Oom.L (Nat.card (Fin f.w))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1438 := Oom.fuse_cancel _ _ _ _ _ _ q1437 q1328 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1439 := Oom.fuse_both _ _ _ _ _ _ q1438 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1440 := Oom.fuse_pos _ _ _ _ _ _ q1439 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1418 (Oom.FM.Forward.toHolds _ _ q1436)
   have q1441 := Oom.fuse_neg _ _ _ _ _ _ q1335 rfl rfl rfl false false q1440
   have q1442 := Oom.FM.Forward.lift2 _ _ _ q1331 q1441 (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q1280 q1327 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1396)
   have q1443 := Oom.fuse_cancel _ _ _ _ _ _ q1317 q1327 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1444 := Oom.fuse_both _ _ _ _ _ _ q1443 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1445 := Oom.fuse_pos _ _ _ _ _ _ q1444 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1442)
   let q1446 := @Oom.L (@Finset.sum (Fin f.w) ℕ _ (@Finset.univ (Fin f.w) (Fintype.ofFinite (Fin f.w))) (fun i => width Bool))
   have q1447 := Oom.fuse_left _ _ _ _ _ _ q1280 q1327 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1448 := Oom.fuse_cancel _ _ _ _ _ _ q1447 q1446 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1449 := Oom.fuse_both _ _ _ _ _ _ q1448 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1450 := Oom.fuse_neg _ _ _ _ _ _ q1449 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1445
   have q1451 := @Oom.sum_bound (Fin f.w) (Fintype.ofFinite (Fin f.w)) (fun i => width Bool)
   have q1452 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1446 (Oom.dot (Int.ofNat 1) q1327 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1451) q1450
   have q1453 := Oom.fuse_cancel _ _ _ _ _ _ q1317 q1446 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1454 := Oom.fuse_both _ _ _ _ _ _ q1453 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1455 := Oom.fuse_pos _ _ _ _ _ _ q1454 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1452)
   let q1456 := Oom.L (tally fun (i : Fin f.w) => width Bool)
   have q1457 := Oom.fuse_left _ _ _ _ _ _ q1280 q1446 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1458 := Oom.fuse_cancel _ _ _ _ _ _ q1457 q1456 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1459 := Oom.fuse_both _ _ _ _ _ _ q1458 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1460 := Oom.fuse_neg _ _ _ _ _ _ q1459 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1455
   have q1461 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1456 (Oom.dot (Int.ofNat 1) q1446 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1325) q1460
   have q1462 := Oom.fuse_cancel _ _ _ _ _ _ q1317 q1456 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1463 := Oom.fuse_both _ _ _ _ _ _ q1462 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1464 := Oom.fuse_pos _ _ _ _ _ _ q1463 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1461)
   have q1465 := Oom.fuse_left _ _ _ _ _ _ q1280 q1456 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1466 := Oom.fuse_cancel _ _ _ _ _ _ q1465 q1318 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1467 := Oom.fuse_both _ _ _ _ _ _ q1466 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1468 := Oom.fuse_neg _ _ _ _ _ _ q1467 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1464
   have q1469 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1318 (Oom.dot (Int.ofNat 1) q1456 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q1322)) q1468
   have q1470 := Oom.fuse_pos _ _ _ _ _ _ q1320 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1469)
   have q1471 := Oom.fuse_left _ _ _ _ _ _ q1280 q1318 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1472 := Oom.fuse_cancel _ _ _ _ _ _ q1471 q1259 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1473 := Oom.fuse_both _ _ _ _ _ _ q1472 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1474 := Oom.fuse_neg _ _ _ _ _ _ q1473 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1470
   let q1475 := Oom.dot (Int.ofNat 1) q1318 Oom.dotZ
   have q1476 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1259 (Oom.dot (Int.ofNat 1) q774 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1259 q1475))) _ q1278 q1315 q1474
   let q1478 := q1258 + q1081
   let q1479 := Oom.L q1478
   let q1480 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1479 q778)
   have q1490 := Oom.fuse_left _ _ _ _ _ _ q1001 q1259 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1491 := Oom.fuse_cancel _ _ _ _ _ _ q1490 q1479 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1492 := Oom.fuse_both _ _ _ _ _ _ q1491 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
   have q1496 := fun (q1477 : Oom.Miss true q1165 → Oom.Miss true q297 → Oom.Miss true q1480 → Oom.Miss true q369 → False) (q1481 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1479 (Oom.dot
     (Int.ofNat 1) q1259 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1479 (Oom.dot (Int.ofNat 1) q1082 Oom.dotZ))) → False) (q1482 : Oom.Miss true q1165) (q1483 : Oom.Miss true q297)
     (q1484 : Oom.Miss true q369) (q1485 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q1259 q778))) (q1486 : Oom.Miss true q1085) => have q1488 := (fun (q1487 : Oom.Miss true q1480) =>
     q1477 q1482 q1483 q1487 q1484 :); have q1495 := (fun (q1489 : Oom.Holds true q1480) => have q1493 := (Oom.fuse_pos _ _ _ _ _ _ q1492 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1485 q1489 :); (q1481 q1493
     (@Oom.fuse_pos _ _ _ _ q1480 q1085 (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ q778 _ q1130 q1479 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 3))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q1486 q1489) :) :); (Oom.pivot _ _ q1488 q1495 :)
   let q1498 := Oom.L (q479 * q1478)
   let q1499 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1498 q368)
   have q1508 := Oom.fuse_left _ _ _ _ _ _ q1150 q1479 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1509 := Oom.fuse_cancel _ _ _ _ _ _ q1508 q1498 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1510 := Oom.fuse_both _ _ _ _ _ _ q1509 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1514 := fun (q1497 : Oom.Miss true q1165 → Oom.Miss true q1499 → Oom.Miss true q297 → False) (q1500 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1498 (Oom.dot
     (Int.ofNat 1) q1479 q1141))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1498 Oom.dotZ)) → False) (q1501 : Oom.Miss true q1165) (q1502 : Oom.Miss true q297) (q1503 : Oom.Miss true q1480)
     (q1504 : Oom.Miss true q369) => have q1506 := (fun (q1505 : Oom.Miss true q1499) => q1497 q1501 q1505 q1502 :); have q1513 := (fun (q1507 : Oom.Holds true q1499) => have q1511 := (Oom.fuse_pos _ _ _ _ _ _ q1510 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1503 q1507 :); (q1500 q1511 (@Oom.fuse_pos _ _ _ _ q1499 q369 (@Oom.fuse_both _ _ _ _ _ q368 (@Oom.fuse_cancel _ _ _ _ q368 q368 q1000 q1498 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _
     (@Eq.refl ℤ (Int.ofNat 1))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q1504 q1507) :) :); (Oom.pivot _ _ q1506 q1513 :)
   let q1516 := Oom.L q12
   let q1517 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1516 (Oom.dot (Int.ofNat 1) q1498 Oom.dotZ))
   let q1519 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1516 q368)
   have q1526 := Oom.fuse_right _ _ _ _ _ _ q788 q1498 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1527 := Oom.fuse_cancel _ _ _ _ _ _ q1526 q1516 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1528 := Oom.fuse_both _ _ _ _ _ _ q1527 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q1531 := fun (q1515 : Oom.Miss false q1517 → False) (q1518 : Oom.Miss true q1165 → Oom.Miss true q1519 → Oom.Miss true q297 → False) (q1520 : Oom.Miss true q1165) (q1521 : Oom.Miss true q1499) (q1522 : Oom.Miss true q297) =>
     have q1524 := (fun (q1523 : Oom.Miss false q1517) => q1515 q1523 :); have q1530 := (fun (q1525 : Oom.Holds false q1517) => have q1529 := (Oom.fuse_pos _ _ _ _ _ _ q1528 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) true _ q1521 q1525 :); (q1518 q1520 q1529 q1522 :) :); (Oom.pivot _ _ q1524 q1530 :)
   have q1532 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q12))
   have q1533 := Oom.fuse_right _ _ _ _ _ _ q63 q1498 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1534 := Oom.fuse_left _ _ _ _ _ _ q1533 (Oom.L q11) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1535 := Oom.fuse_cancel _ _ _ _ _ _ q1534 q1516 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1536 := Oom.fuse_both _ _ _ _ _ _ q1535 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1537 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1498 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1538 := Oom.fuse_cancel _ _ _ _ _ _ q1537 (Oom.L q11) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1539 := Oom.fuse_both _ _ _ _ _ _ q1538 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1540 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q11) (Oom.dot (Int.ofNat 1) q1498 Oom.dotZ))) (@Oom.Laws.L_leRow q11 _ (@Oom.eq_le q11 _ rfl))
   have q1541 := Oom.fuse_pos _ _ _ _ _ _ q1539 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1540
   have q1542 := Oom.fuse_neg _ _ _ _ _ _ q1536 rfl rfl rfl false false q1541
   have q1543 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q10))
   have q1544 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q5 + 0)))
   let q1545 := Oom.L (q5 + 0)
   have q1546 := Oom.fuse_cancel _ _ _ _ _ _ q1198 q1545 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1547 := Oom.fuse_both _ _ _ _ _ _ q1546 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1548 := Oom.fuse_neg _ _ _ _ _ _ q1547 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1203
   have q1549 := Oom.fuse_both _ _ _ _ _ _ q1230 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1550 := Oom.fuse_pos _ _ _ _ _ _ q1549 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1229)
   have q1551 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1545 Oom.dotZ))) _ q1550
   have q1552 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1545 (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q1544) q1548 q1551
   have q1553 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1545 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1554 := Oom.fuse_both _ _ _ _ _ _ q1553 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1555 := Oom.fuse_pos _ _ _ _ _ _ q1554 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1552)
   have q1556 := Oom.fuse_left _ _ _ _ _ _ q63 q1545 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1557 := Oom.L q10
   have q1558 := Oom.fuse_cancel _ _ _ _ _ _ q1556 q1557 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1559 := Oom.fuse_both _ _ _ _ _ _ q1558 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1560 := Oom.fuse_neg _ _ _ _ _ _ q1559 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1555
   have q1561 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1557 (Oom.dot (Int.ofNat 1) q1545 Oom.dotZ)))) _ _ (And.right q1543) q1560 (@Oom.FM.Forward.constImp _ _ q1248)
   have q1562 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1557 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1563 := Oom.fuse_both _ _ _ _ _ _ q1562 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1564 := Oom.fuse_pos _ _ _ _ _ _ q1563 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1561)
   have q1565 := Oom.FM.Forward.constImp (Oom.Miss false q1517) _ q1564
   have q1566 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1516 (Oom.dot (Int.ofNat 1) (Oom.L q11) Oom.dotZ)))) _ _ (And.right q1532) q1542 q1565
   let q1568 := Oom.L q24
   let q1569 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1568 (Oom.dot (Int.ofNat 1) q364 (Oom.dot (Int.ofNat 104) q96 (Oom.dot (Int.ofNat 20000) q44 q29))))
   have q1577 := Oom.fuse_both _ _ _ _ _ _ q493 q44 (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 20000) (Int.negSucc 9999999999999999999999999999999999979999) rfl
   have q1578 := Oom.fuse_cancel _ _ _ _ _ _ q1577 q96 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1579 := Oom.fuse_cancel _ _ _ _ _ _ q1578 q364 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1580 := Oom.fuse_cancel _ _ _ _ _ _ q1579 q1568 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1581 := Oom.fuse_both _ _ _ _ _ _ q1580 Oom.dotU (Int.ofNat 2) (Int.ofNat 5) (Int.ofNat 7) rfl
   have q1584 := fun (q1567 : Oom.Miss false q1569 → False) (q1570 : Oom.Miss true q1165 → Oom.Miss true q1519 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1568 q368)) → False) (q1571 : Oom.Miss true q1165)
     (q1572 : Oom.Miss true q1519) (q1573 : Oom.Miss true q297) => have q1575 := (fun (q1574 : Oom.Miss false q1569) => q1567 q1574 :); have q1583 := (fun (q1576 : Oom.Holds false q1569) =>
     have q1582 := (Oom.fuse_pos _ _ _ _ _ _ q1581 rfl rfl rfl true _ q1573 q1576 :); (q1570 q1571 q1572 q1582 :) :); (Oom.pivot _ _ q1575 q1583 :)
   let q1585 := @Oom.L (@Finset.sum (Fin q3) ℕ _ (@Finset.univ (Fin q3) (Fintype.ofFinite (Fin q3))) (fun i => q23))
   have q1586 := Oom.fuse_right _ _ _ _ _ _ q664 q96 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q1587 := Oom.fuse_right _ _ _ _ _ _ q1586 q364 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1588 := Oom.fuse_left _ _ _ _ _ _ q1587 q1585 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1589 := Oom.fuse_cancel _ _ _ _ _ _ q1588 q1568 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1590 := Oom.fuse_both _ _ _ _ _ _ q1589 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) rfl
   have q1591 := Oom.fuse_cancel _ _ _ _ _ _ q740 q96 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1592 := Oom.fuse_cancel _ _ _ _ _ _ q1591 q364 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1593 := Oom.fuse_cancel _ _ _ _ _ _ q1592 q1585 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1594 := Oom.fuse_both _ _ _ _ _ _ q1593 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q1596 := peak fun (i : Fin q3) => q23
   let q1597 := Oom.L (q474 * q1596)
   let q1598 := Oom.L q1596
   have q1601 := fun (q1595 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1597 (Oom.dot (Int.ofNat 1) q1598 q636)))) (q1599 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1597 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q474 q1596 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1597 _ _ _ (@Oom.Order.step _ _ _ q1598 _ q636 rfl) rfl) q1595) q1599
   have q1602 := Oom.fuse_left _ _ _ _ _ _ q1587 (Oom.L q474) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1603 := Oom.fuse_left _ _ _ _ _ _ q1602 q1598 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1604 := Oom.fuse_cancel _ _ _ _ _ _ q1603 q1597 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1605 := Oom.fuse_both _ _ _ _ _ _ q1604 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q1606 := Oom.fuse_cancel _ _ _ _ _ _ q695 q96 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1607 := Oom.fuse_cancel _ _ _ _ _ _ q1606 q364 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1608 := Oom.fuse_left _ _ _ _ _ _ q1607 (Oom.L q474) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1609 := Oom.fuse_cancel _ _ _ _ _ _ q1608 q1598 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1610 := Oom.fuse_both _ _ _ _ _ _ q1609 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
   have q1612 := peak_le (fun (q1611 : Fin q3) => Nat.le_refl q23)
   let q1613 := Oom.L q23
   have q1614 := Oom.fuse_right _ _ _ _ _ _ q516 q96 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q1615 := Oom.fuse_right _ _ _ _ _ _ q1614 q364 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1616 := Oom.fuse_left _ _ _ _ _ _ q1615 q1613 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1617 := Oom.fuse_cancel _ _ _ _ _ _ q1616 q1598 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1618 := Oom.fuse_both _ _ _ _ _ _ q1617 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) rfl
   have q1619 := Oom.fuse_cancel _ _ _ _ _ _ q493 q96 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1620 := Oom.fuse_cancel _ _ _ _ _ _ q1619 q364 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1621 := Oom.fuse_cancel _ _ _ _ _ _ q1620 q1613 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1622 := Oom.fuse_both _ _ _ _ _ _ q1621 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1623 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q23))
   let q1625 := Oom.L q22
   let q1626 := Oom.L (width (Option (Call f.b f.w)))
   have q1629 := fun (q1624 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1625 (Oom.dot (Int.ofNat 1) q1626 (Oom.dot (Int.ofNat 1) (Oom.L 4) Oom.dotZ))))) (q1627 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1625 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q22)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1625 _ _ _
     (@Oom.Order.step _ _ _ q1626 _ _ rfl) rfl) q1624) q1627
   have q1630 := Oom.fuse_left _ _ _ _ _ _ q1615 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1631 := Oom.fuse_left _ _ _ _ _ _ q1630 q1626 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1632 := Oom.fuse_cancel _ _ _ _ _ _ q1631 q1625 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1633 := Oom.fuse_both _ _ _ _ _ _ q1632 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q1634 := Oom.eq_le _ _ (@width_option _ _ (@Call.bus_pin f.b f.w))
   have q1635 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (width (Call f.b f.w) + 1))
   have q1637 := @instFinitePinForall _ _ _ q14 (fun (q1636 : Fin f.b) => @instFinitePinFin f.b)
   have q1639 := @instFinitePinForall _ _ _ q1323 (fun (q1321 : Fin f.w) => instFinitePinBool)
   have q1640 := @instFinitePinForall _ _ _ q14 (fun (q1638 : Fin f.b) => q1639)
   have q1641 := @width_prod _ _ _ _ q1637 (@instFinitePinProd _ _ _ _ q1640 q1640)
   let q1642 := width ((Fin f.b → Fin f.w → Bool) × (Fin f.b → Fin f.w → Bool))
   have q1643 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (width (Fin f.b → Fin f.b) + q1642))
   let q1644 := Oom.L (width (Fin f.b → Fin f.b))
   have q1645 := Oom.fuse_left _ _ _ _ _ _ q493 q96 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1646 := Oom.fuse_cancel _ _ _ _ _ _ q1645 q364 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1647 := Oom.fuse_cancel _ _ _ _ _ _ q1646 q1644 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1648 := Oom.fuse_both _ _ _ _ _ _ q1647 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1649 := @width_pi _ _ _ q14 (fun (q1636 : Fin f.b) => @instFinitePinFin f.b)
   have q1650 := Oom.fuse_right _ _ _ _ _ _ q516 q364 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q1651 := Oom.L (tally fun (i : Fin f.b) => width (Fin f.b))
   have q1652 := Oom.fuse_left _ _ _ _ _ _ q1650 q1651 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1653 := Oom.fuse_cancel _ _ _ _ _ _ q1652 q1644 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1654 := Oom.fuse_both _ _ _ _ _ _ q1653 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1655 := @Eq.refl ℕ (@Finset.sum (Fin f.b) ℕ _ (@Finset.univ (Fin f.b) (Fintype.ofFinite (Fin f.b))) (fun i => width (Fin f.b)))
   have q1656 := Oom.eq_le (tally fun (i : Fin f.b) => width (Fin f.b)) _ q1655
   let q1658 := Oom.L (q685 * peak fun (i : Fin f.b) => width (Fin f.b))
   let q1659 := Oom.L (peak fun (i : Fin f.b) => width (Fin f.b))
   have q1662 := fun (q1657 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1658 (Oom.dot (Int.ofNat 1) q1659 (Oom.dot (Int.ofNat 1) q687 Oom.dotZ))))) (q1660 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1658 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q685 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1658 _ _ _ (@Oom.Order.step _ _ q687 q1659 _ _ rfl) rfl) q1657) q1660
   have q1663 := Oom.fuse_left _ _ _ _ _ _ q1650 q687 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1664 := Oom.fuse_left _ _ _ _ _ _ q1663 q1659 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1665 := Oom.fuse_cancel _ _ _ _ _ _ q1664 q1658 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1666 := Oom.fuse_both _ _ _ _ _ _ q1665 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1667 := Oom.fuse_cancel _ _ _ _ _ _ q377 q364 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1668 := Oom.fuse_left _ _ _ _ _ _ q1667 q687 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1669 := Oom.fuse_cancel _ _ _ _ _ _ q1668 q1659 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1670 := Oom.fuse_both _ _ _ _ _ _ q1669 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1672 := fun (q1671 : Fin f.b) => Nat.le_refl (width (Fin f.b))
   have q1673 := Oom.fuse_left _ _ _ _ _ _ q441 q934 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1674 := Oom.fuse_cancel _ _ _ _ _ _ q1673 q1659 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1675 := Oom.fuse_both _ _ _ _ _ _ q1674 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1676 := Oom.fuse_cancel _ _ _ _ _ _ q445 q934 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1677 := Oom.fuse_both _ _ _ _ _ _ q1676 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1678 := Oom.fuse_pos _ _ _ _ _ _ q1677 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q981)
   have q1679 := Oom.fuse_neg _ _ _ _ _ _ q1675 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1678
   have q1680 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1659 (Oom.dot (Int.ofNat 1) q934 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q1672)) q1679
   have q1681 := Oom.fuse_pos _ _ _ _ _ _ q1670 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ q32 q29 _ q493 q687 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q727)) (Oom.FM.Forward.toHolds _ _ q1680)
   have q1682 := Oom.fuse_neg _ _ _ _ _ _ q1666 rfl rfl rfl false false q1681
   have q1683 := Oom.fuse_both _ _ _ _ _ _ q1667 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1684 := Oom.fuse_both _ _ _ _ _ _ q493 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q1685 := Oom.fuse_pos _ _ _ _ _ _ q1684 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.V_floor q28))
   have q1686 := Oom.fuse_pos _ _ _ _ _ _ q1683 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1685 q1395
   have q1687 := Oom.fuse_cancel _ _ _ _ _ _ q1650 q1658 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1688 := Oom.fuse_both _ _ _ _ _ _ q1687 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1689 := Oom.fuse_neg _ _ _ _ _ _ q1688 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1686
   have q1690 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1662 q1682 q1689)
   have q1691 := Oom.fuse_cancel _ _ _ _ _ _ q493 q364 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1692 := Oom.fuse_cancel _ _ _ _ _ _ q1691 q1658 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1693 := Oom.fuse_both _ _ _ _ _ _ q1692 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1694 := Oom.fuse_pos _ _ _ _ _ _ q1693 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1690
   let q1695 := @Oom.L (@Finset.sum (Fin f.b) ℕ _ (@Finset.univ (Fin f.b) (Fintype.ofFinite (Fin f.b))) (fun i => width (Fin f.b)))
   have q1696 := Oom.fuse_left _ _ _ _ _ _ q1650 q1658 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1697 := Oom.fuse_cancel _ _ _ _ _ _ q1696 q1695 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1698 := Oom.fuse_both _ _ _ _ _ _ q1697 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1699 := Oom.fuse_neg _ _ _ _ _ _ q1698 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1694
   have q1700 := @Oom.sum_bound (Fin f.b) (Fintype.ofFinite (Fin f.b)) (fun i => width (Fin f.b))
   have q1701 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1695 (Oom.dot (Int.ofNat 1) q1658 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1700) q1699
   have q1702 := Oom.fuse_cancel _ _ _ _ _ _ q1691 q1695 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1703 := Oom.fuse_both _ _ _ _ _ _ q1702 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1704 := Oom.fuse_pos _ _ _ _ _ _ q1703 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1701)
   have q1705 := Oom.fuse_left _ _ _ _ _ _ q1650 q1695 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1706 := Oom.fuse_cancel _ _ _ _ _ _ q1705 q1651 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1707 := Oom.fuse_both _ _ _ _ _ _ q1706 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1708 := Oom.fuse_neg _ _ _ _ _ _ q1707 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1704
   have q1709 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1651 (Oom.dot (Int.ofNat 1) q1695 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1656) q1708
   have q1710 := Oom.fuse_cancel _ _ _ _ _ _ q1691 q1651 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1711 := Oom.fuse_both _ _ _ _ _ _ q1710 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1712 := Oom.fuse_pos _ _ _ _ _ _ q1711 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1709)
   have q1713 := Oom.fuse_neg _ _ _ _ _ _ q1654 rfl rfl rfl false false q1712
   have q1714 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1644 (Oom.dot (Int.ofNat 1) q1651 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q1649)) q1713
   have q1715 := Oom.fuse_pos _ _ _ _ _ _ q1648 rfl rfl rfl true _ q1383 (Oom.FM.Forward.toHolds _ _ q1714)
   let q1716 := Oom.L (width (Fin f.b → Fin f.b) + q1642)
   have q1717 := Oom.fuse_left _ _ _ _ _ _ q1615 q1644 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1718 := Oom.fuse_cancel _ _ _ _ _ _ q1717 q1716 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1719 := Oom.fuse_both _ _ _ _ _ _ q1718 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1720 := Oom.fuse_neg _ _ _ _ _ _ q1719 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1715
   let q1721 := width (Fin f.b → Fin f.w → Bool)
   have q1722 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q1721 + q1721))
   have q1723 := @width_pi _ _ _ q14 (fun (q1638 : Fin f.b) => q1639)
   let q1725 := Oom.L (q685 * peak fun (i : Fin f.b) => q1257)
   let q1726 := Oom.L (peak fun (i : Fin f.b) => q1257)
   have q1729 := fun (q1724 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1725 (Oom.dot (Int.ofNat 1) q1726 (Oom.dot (Int.ofNat 1) q687 Oom.dotZ))))) (q1727 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q1725 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q685 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1725 _ _ _ (@Oom.Order.step _ _ q687 q1726 _ _ rfl) rfl) q1724) q1727
   have q1730 := Oom.fuse_left _ _ _ _ _ _ q1615 q687 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1731 := Oom.fuse_left _ _ _ _ _ _ q1730 q1726 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1732 := Oom.fuse_cancel _ _ _ _ _ _ q1731 q1725 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1733 := Oom.fuse_both _ _ _ _ _ _ q1732 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1734 := Oom.fuse_cancel _ _ _ _ _ _ q377 q96 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q1735 := Oom.fuse_cancel _ _ _ _ _ _ q1734 q364 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1736 := Oom.fuse_left _ _ _ _ _ _ q1735 q687 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1737 := Oom.fuse_cancel _ _ _ _ _ _ q1736 q1726 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1738 := Oom.fuse_both _ _ _ _ _ _ q1737 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q1740 := peak_le (fun (q1739 : Fin f.b) => Nat.le_refl q1257)
   have q1741 := Oom.fuse_cancel _ _ _ _ _ _ q1471 q1726 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1742 := Oom.fuse_both _ _ _ _ _ _ q1741 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1743 := Oom.fuse_neg _ _ _ _ _ _ q1742 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1470
   have q1744 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1726 q1475))) _ (Oom.Laws.L_leRow _ _ q1740) q1743
   have q1745 := Oom.fuse_pos _ _ _ _ _ _ q1738 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ q32 q29 _ q493 q687 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q727)) (Oom.FM.Forward.toHolds _ _ q1744)
   have q1746 := Oom.fuse_neg _ _ _ _ _ _ q1733 rfl rfl rfl false false q1745
   have q1747 := Oom.fuse_left _ _ _ _ _ _ q351 (Oom.V q28) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1748 := Oom.fuse_right _ _ _ _ _ _ q1747 q44 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 103999999999999999999999999999999999999999999999999999999) rfl
   have q1749 := Oom.fuse_cancel _ _ _ _ _ _ q1748 q96 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1750 := Oom.fuse_both _ _ _ _ _ _ q1749 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1751 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
   have q1752 := Oom.fuse_left _ _ _ _ _ _ q1751 (Oom.V q28) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1753 := Oom.fuse_cancel _ _ _ _ _ _ q1752 q44 (Int.negSucc 103999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1754 := Oom.fuse_both _ _ _ _ _ _ q1753 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q1377
   have q1755 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q1756 := Oom.fuse_cancel _ _ _ _ _ _ q1755 (Oom.V q28) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1757 := Oom.fuse_both _ _ _ _ _ _ q1756 Oom.dotU (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 0) (Int.negSucc 0) q1377
   have q1758 := Oom.FM.Forward.toHolds _ _ (Oom.Laws.V_floor q28)
   have q1759 := Oom.fuse_pos _ _ _ _ _ _ q1757 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1758
   have q1760 := Oom.fuse_pos _ _ _ _ _ _ q1754 rfl rfl rfl true _ q1759 q573
   have q1761 := Oom.fuse_pos _ _ _ _ _ _ q1750 rfl rfl rfl true _ q1760 q1303
   have q1762 := Oom.fuse_left _ _ _ _ _ _ q377 q96 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q1763 := Oom.fuse_cancel _ _ _ _ _ _ q1762 q364 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1764 := Oom.fuse_both _ _ _ _ _ _ q1763 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1765 := Oom.fuse_pos _ _ _ _ _ _ q1764 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1761 q1395
   have q1766 := Oom.fuse_cancel _ _ _ _ _ _ q1615 q1725 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1767 := Oom.fuse_both _ _ _ _ _ _ q1766 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1768 := Oom.fuse_neg _ _ _ _ _ _ q1767 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1765
   have q1769 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1729 q1746 q1768)
   have q1770 := Oom.fuse_cancel _ _ _ _ _ _ q1620 q1725 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1771 := Oom.fuse_both _ _ _ _ _ _ q1770 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1772 := Oom.fuse_pos _ _ _ _ _ _ q1771 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1769
   let q1773 := @Oom.L (@Finset.sum (Fin f.b) ℕ _ (@Finset.univ (Fin f.b) (Fintype.ofFinite (Fin f.b))) (fun i => q1257))
   have q1774 := Oom.fuse_left _ _ _ _ _ _ q1615 q1725 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1775 := Oom.fuse_cancel _ _ _ _ _ _ q1774 q1773 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1776 := Oom.fuse_both _ _ _ _ _ _ q1775 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1777 := Oom.fuse_neg _ _ _ _ _ _ q1776 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1772
   have q1778 := @Oom.sum_bound (Fin f.b) (Fintype.ofFinite (Fin f.b)) (fun i => q1257)
   have q1779 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1773 (Oom.dot (Int.ofNat 1) q1725 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1778) q1777
   have q1780 := Oom.fuse_cancel _ _ _ _ _ _ q1620 q1773 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1781 := Oom.fuse_both _ _ _ _ _ _ q1780 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1782 := Oom.fuse_pos _ _ _ _ _ _ q1781 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1779)
   let q1783 := Oom.L (tally fun (i : Fin f.b) => q1257)
   have q1784 := Oom.fuse_left _ _ _ _ _ _ q1615 q1773 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1785 := Oom.fuse_cancel _ _ _ _ _ _ q1784 q1783 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1786 := Oom.fuse_both _ _ _ _ _ _ q1785 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1787 := Oom.fuse_neg _ _ _ _ _ _ q1786 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1782
   have q1788 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1783 (Oom.dot (Int.ofNat 1) q1773 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q1787
   have q1789 := Oom.fuse_cancel _ _ _ _ _ _ q1620 q1783 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1790 := Oom.fuse_both _ _ _ _ _ _ q1789 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1791 := Oom.fuse_pos _ _ _ _ _ _ q1790 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1788)
   let q1792 := Oom.L q1721
   have q1793 := Oom.fuse_left _ _ _ _ _ _ q1615 q1783 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1794 := Oom.fuse_cancel _ _ _ _ _ _ q1793 q1792 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1795 := Oom.fuse_both _ _ _ _ _ _ q1794 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1796 := Oom.fuse_neg _ _ _ _ _ _ q1795 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1791
   have q1797 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1792 (Oom.dot (Int.ofNat 1) q1783 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q1723)) q1796
   have q1798 := Oom.fuse_cancel _ _ _ _ _ _ q1620 q1792 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1799 := Oom.fuse_both _ _ _ _ _ _ q1798 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1800 := Oom.fuse_pos _ _ _ _ _ _ q1799 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1797)
   let q1801 := Oom.L (q1721 + q1721)
   have q1802 := Oom.fuse_left _ _ _ _ _ _ q1615 q1792 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1803 := Oom.fuse_cancel _ _ _ _ _ _ q1802 q1801 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1804 := Oom.fuse_both _ _ _ _ _ _ q1803 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1805 := Oom.fuse_neg _ _ _ _ _ _ q1804 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1800
   let q1806 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1801 (Oom.dot (Int.ofNat 1) q1792 Oom.dotZ))
   have q1807 := Oom.FM.Forward.lift2 (Oom.Miss false q1806) (Oom.Miss false q1806) _ (And.left q1722) q1805 q1805
   have q1808 := Oom.fuse_cancel _ _ _ _ _ _ q1620 q1801 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1809 := Oom.fuse_both _ _ _ _ _ _ q1808 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1810 := Oom.fuse_pos _ _ _ _ _ _ q1809 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1807)
   let q1811 := Oom.L q1642
   have q1812 := Oom.fuse_left _ _ _ _ _ _ q1615 q1801 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1813 := Oom.fuse_cancel _ _ _ _ _ _ q1812 q1811 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1814 := Oom.fuse_both _ _ _ _ _ _ q1813 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1815 := Oom.fuse_neg _ _ _ _ _ _ q1814 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1810
   have q1816 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1811 (Oom.dot (Int.ofNat 1) q1801 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q1642 _ (@Oom.eq_le q1642 _
     (@width_prod _ _ _ _ q1640 q1640))) q1815
   have q1817 := Oom.fuse_cancel _ _ _ _ _ _ q1620 q1811 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1818 := Oom.fuse_both _ _ _ _ _ _ q1817 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1819 := Oom.fuse_pos _ _ _ _ _ _ q1818 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1816)
   have q1820 := Oom.fuse_left _ _ _ _ _ _ q1615 q1811 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1821 := Oom.fuse_cancel _ _ _ _ _ _ q1820 q1716 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1822 := Oom.fuse_both _ _ _ _ _ _ q1821 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q1823 := Oom.fuse_neg _ _ _ _ _ _ q1822 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1819
   have q1824 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1716 (Oom.dot (Int.ofNat 1) q1644 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1716
     (Oom.dot (Int.ofNat 1) q1811 Oom.dotZ)))) _ (And.left q1643) q1720 q1823
   have q1825 := Oom.fuse_cancel _ _ _ _ _ _ q1620 q1716 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1826 := Oom.fuse_both _ _ _ _ _ _ q1825 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1827 := Oom.fuse_pos _ _ _ _ _ _ q1826 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1824)
   let q1828 := Oom.L (width ((Fin f.b → Fin f.b) × (Fin f.b → Fin f.w → Bool) × (Fin f.b → Fin f.w → Bool)))
   have q1829 := Oom.fuse_left _ _ _ _ _ _ q1615 q1716 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1830 := Oom.fuse_cancel _ _ _ _ _ _ q1829 q1828 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1831 := Oom.fuse_both _ _ _ _ _ _ q1830 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q1832 := Oom.fuse_neg _ _ _ _ _ _ q1831 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1827
   have q1833 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1828 (Oom.dot (Int.ofNat 1) q1716 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q1641)) q1832
   have q1834 := Oom.fuse_cancel _ _ _ _ _ _ q1620 q1828 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1835 := Oom.fuse_both _ _ _ _ _ _ q1834 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1836 := Oom.fuse_pos _ _ _ _ _ _ q1835 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1833)
   let q1837 := Oom.L (width (Call f.b f.w))
   have q1838 := Oom.fuse_left _ _ _ _ _ _ q1615 q1828 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1839 := Oom.fuse_cancel _ _ _ _ _ _ q1838 q1837 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1840 := Oom.fuse_both _ _ _ _ _ _ q1839 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q1841 := Oom.fuse_neg _ _ _ _ _ _ q1840 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1836
   have q1842 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1837 (Oom.dot (Int.ofNat 1) q1828 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Call.bus_width _ _))) q1841
   have q1843 := Oom.fuse_cancel _ _ _ _ _ _ q1620 q1837 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1844 := Oom.fuse_both _ _ _ _ _ _ q1843 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1845 := Oom.fuse_pos _ _ _ _ _ _ q1844 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1842)
   let q1846 := Oom.L (width (Call f.b f.w) + 1)
   have q1847 := Oom.fuse_left _ _ _ _ _ _ q1615 q1837 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1848 := Oom.fuse_cancel _ _ _ _ _ _ q1847 q1846 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1849 := Oom.fuse_both _ _ _ _ _ _ q1848 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q1850 := Oom.fuse_neg _ _ _ _ _ _ q1849 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1845
   have q1851 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002)
   have q1852 := Oom.fuse_cancel _ _ _ _ _ _ q1851 (Oom.V q28) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1853 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q1854 := Oom.fuse_both _ _ _ _ _ _ q1852 Oom.dotU (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001) (Int.ofNat 0) (Int.negSucc 0) q1853
   have q1855 := Oom.fuse_pos _ _ _ _ _ _ q1854 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1758
   have q1856 := Oom.fuse_both _ _ _ _ _ _ q1753 Oom.dotU (Int.negSucc 1) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001) rfl
   have q1857 := Oom.fuse_pos _ _ _ _ _ _ q1856 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1855 q573
   have q1858 := Oom.fuse_both _ _ _ _ _ _ q1749 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
   have q1859 := Oom.fuse_pos _ _ _ _ _ _ q1858 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1857 q1303
   have q1860 := Oom.fuse_both _ _ _ _ _ _ q1763 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
   have q1861 := Oom.fuse_pos _ _ _ _ _ _ q1860 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1859 q1395
   have q1862 := Oom.fuse_left _ _ _ _ _ _ q1762 q364 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1863 := Oom.fuse_cancel _ _ _ _ _ _ q1862 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1864 := Oom.fuse_both _ _ _ _ _ _ q1863 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q1865 := Oom.fuse_pos _ _ _ _ _ _ q1864 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1861 q681
   have q1866 := Oom.fuse_left _ _ _ _ _ _ q1615 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1867 := Oom.fuse_cancel _ _ _ _ _ _ q1866 q1846 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1868 := Oom.fuse_both _ _ _ _ _ _ q1867 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q1869 := Oom.fuse_neg _ _ _ _ _ _ q1868 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1865
   have q1870 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1846 (Oom.dot (Int.ofNat 1) q1837 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1846
     (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (And.left q1635) q1850 q1869
   have q1871 := Oom.fuse_cancel _ _ _ _ _ _ q1620 q1846 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1872 := Oom.fuse_both _ _ _ _ _ _ q1871 Oom.dotU (Int.negSucc 2) (Int.ofNat 3) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1873 := Oom.fuse_pos _ _ _ _ _ _ q1872 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1870)
   have q1874 := Oom.fuse_left _ _ _ _ _ _ q1615 q1846 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1875 := Oom.fuse_cancel _ _ _ _ _ _ q1874 q1626 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1876 := Oom.fuse_both _ _ _ _ _ _ q1875 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
   have q1877 := Oom.fuse_neg _ _ _ _ _ _ q1876 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1873
   have q1878 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1626 (Oom.dot (Int.ofNat 1) q1846 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1634) q1877
   have q1879 := Oom.fuse_left _ _ _ _ _ _ q1620 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1880 := Oom.fuse_cancel _ _ _ _ _ _ q1879 q1626 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1881 := Oom.fuse_both _ _ _ _ _ _ q1880 Oom.dotU (Int.negSucc 4) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
   have q1882 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L 4) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1883 := Oom.fuse_both _ _ _ _ _ _ q1882 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
   have q1884 := Oom.fuse_pos _ _ _ _ _ _ q1883 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 4 rfl 2 (@Eq.refl Bool true)))
   have q1885 := Oom.fuse_pos _ _ _ _ _ _ q1881 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1884 (Oom.FM.Forward.toHolds _ _ q1878)
   have q1886 := Oom.fuse_neg _ _ _ _ _ _ q1633 rfl rfl rfl false false q1885
   have q1887 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006)
   have q1888 := Oom.fuse_cancel _ _ _ _ _ _ q1887 (Oom.V q28) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q1889 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005)
   have q1890 := Oom.fuse_both _ _ _ _ _ _ q1888 Oom.dotU (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005) (Int.ofNat 0) (Int.negSucc 0) q1889
   have q1891 := Oom.fuse_pos _ _ _ _ _ _ q1890 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1758
   have q1892 := Oom.fuse_both _ _ _ _ _ _ q1753 Oom.dotU (Int.negSucc 5) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005) rfl
   have q1893 := Oom.fuse_pos _ _ _ _ _ _ q1892 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1891 q573
   have q1894 := Oom.fuse_both _ _ _ _ _ _ q1749 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 5) rfl
   have q1895 := Oom.fuse_pos _ _ _ _ _ _ q1894 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1893 q1303
   have q1896 := Oom.fuse_both _ _ _ _ _ _ q1763 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 5) rfl
   have q1897 := Oom.fuse_pos _ _ _ _ _ _ q1896 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1895 q1395
   have q1898 := Oom.fuse_cancel _ _ _ _ _ _ q1615 q1625 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1899 := Oom.fuse_both _ _ _ _ _ _ q1898 Oom.dotU (Int.negSucc 0) (Int.ofNat 5) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
   have q1900 := Oom.fuse_neg _ _ _ _ _ _ q1899 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1897
   have q1901 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1629 q1886 q1900)
   have q1902 := Oom.fuse_cancel _ _ _ _ _ _ q1620 q1625 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1903 := Oom.fuse_both _ _ _ _ _ _ q1902 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1904 := Oom.fuse_pos _ _ _ _ _ _ q1903 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1901
   have q1905 := Oom.fuse_left _ _ _ _ _ _ q1615 q1625 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1906 := Oom.fuse_cancel _ _ _ _ _ _ q1905 q1613 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q1907 := Oom.fuse_both _ _ _ _ _ _ q1906 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q1908 := Oom.fuse_neg _ _ _ _ _ _ q1907 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1904
   have q1909 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q21))
   have q1910 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q20))
   have q1911 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q19))
   have q1912 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q18))
   have q1913 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q17))
   have q1914 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q16))
   have q1915 := @Eq.refl ℕ (@Finset.sum (Fin f.b) ℕ _ (@Finset.univ (Fin f.b) (Fintype.ofFinite (Fin f.b))) (fun i => 0))
   have q1916 := @Eq.refl ℕ (q685 * peak fun (i : Fin f.b) => OfNat.ofNat (nat_lit 0))
   have q1917 := And.right (And.right (Oom.Laws.L_mulRow_up _ _ _ q1916))
   have q1919 := Oom.Laws.L_leRow _ _ (peak_le (fun (q1918 : Fin f.b) => Nat.le_refl 0))
   have q1920 := Oom.fuse_cancel _ _ _ _ _ _ q1198 (Oom.L (peak fun (i : Fin f.b) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1921 := Oom.fuse_both _ _ _ _ _ _ q1920 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1922 := Oom.fuse_neg _ _ _ _ _ _ q1921 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1203
   have q1923 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : Fin f.b) => OfNat.ofNat (nat_lit 0))) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L
     (OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ q1919 q1922
   have q1924 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L (peak fun (i : Fin f.b) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1925 := Oom.fuse_both _ _ _ _ _ _ q1924 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1926 := Oom.fuse_pos _ _ _ _ _ _ q1925 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1923)
   let q1927 := Oom.L (q685 * peak fun (i : Fin f.b) => OfNat.ofNat (nat_lit 0))
   let q1928 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1927 Oom.dotZ)
   have q1929 := Oom.FM.Forward.constImp (Oom.Miss false q1928) _ q1926
   have q1930 := Oom.FM.Forward.lift2 (Oom.Miss false q1928) _ _ q1917 (@Oom.FM.Forward.trivialImp _) q1929
   have q1931 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1927 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1932 := Oom.fuse_both _ _ _ _ _ _ q1931 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1933 := Oom.fuse_pos _ _ _ _ _ _ q1932 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1930)
   have q1934 := Oom.fuse_left _ _ _ _ _ _ q63 q1927 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1935 := Oom.fuse_cancel _ _ _ _ _ _ q1934 (@Oom.L (@Finset.sum (Fin f.b) ℕ _ (@Finset.univ (Fin f.b) (Fintype.ofFinite (Fin f.b))) (fun i => 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1936 := Oom.fuse_both _ _ _ _ _ _ q1935 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1937 := Oom.fuse_neg _ _ _ _ _ _ q1936 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1933
   have q1938 := @Oom.sum_bound (Fin f.b) (Fintype.ofFinite (Fin f.b)) (fun i => 0)
   have q1939 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Fin f.b) ℕ _ (@Finset.univ (Fin f.b) (Fintype.ofFinite (Fin f.b))) (fun i => 0))) (Oom.dot
     (Int.ofNat 1) q1927 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1938) q1937
   have q1940 := Oom.fuse_cancel _ _ _ _ _ _ q72 (@Oom.L (@Finset.sum (Fin f.b) ℕ _ (@Finset.univ (Fin f.b) (Fintype.ofFinite (Fin f.b))) (fun i => 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1941 := Oom.fuse_both _ _ _ _ _ _ q1940 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1942 := Oom.fuse_pos _ _ _ _ _ _ q1941 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1939)
   have q1943 := Oom.fuse_left _ _ _ _ _ _ q63 (@Oom.L (@Finset.sum (Fin f.b) ℕ _ (@Finset.univ (Fin f.b) (Fintype.ofFinite (Fin f.b))) (fun i => 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q1944 := Oom.fuse_cancel _ _ _ _ _ _ q1943 (Oom.L q15) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1945 := Oom.fuse_both _ _ _ _ _ _ q1944 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1946 := Oom.fuse_neg _ _ _ _ _ _ q1945 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1942
   have q1947 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L q15) (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum (Fin f.b) ℕ _ (@Finset.univ (Fin f.b) (Fintype.ofFinite (Fin f.b)))
     (fun i => 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le q15 _ q1915)) q1946
   have q1948 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.L q15) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1949 := Oom.fuse_both _ _ _ _ _ _ q1948 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1950 := Oom.fuse_pos _ _ _ _ _ _ q1949 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1947)
   have q1951 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.L q15) (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1952 := Oom.L q16
   have q1953 := Oom.fuse_cancel _ _ _ _ _ _ q1951 q1952 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1954 := Oom.fuse_both _ _ _ _ _ _ q1953 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1955 := Oom.fuse_neg _ _ _ _ _ _ q1954 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1950
   have q1956 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1952 (Oom.dot (Int.ofNat 1) (Oom.L q15) Oom.dotZ)))) _ _ (And.right q1914) q1955 (@Oom.FM.Forward.constImp _ _
     (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ q1948 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl)
     (Oom.FM.Forward.toHolds _ _ q1947)))
   have q1957 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1952 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1958 := Oom.fuse_both _ _ _ _ _ _ q1957 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1959 := Oom.fuse_pos _ _ _ _ _ _ q1958 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1956)
   have q1960 := Oom.fuse_left _ _ _ _ _ _ q63 q1952 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1961 := Oom.L q17
   have q1962 := Oom.fuse_cancel _ _ _ _ _ _ q1960 q1961 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1963 := Oom.fuse_both _ _ _ _ _ _ q1962 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q1964 := Oom.fuse_neg _ _ _ _ _ _ q1963 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1959
   have q1965 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1961 (Oom.dot (Int.ofNat 1) q1952 Oom.dotZ)))) _ _ (And.right q1913) q1964 (@Oom.FM.Forward.constImp _ _
     (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ q1948 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl)
     (Oom.FM.Forward.toHolds _ _ q1947)))
   have q1966 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1961 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1967 := Oom.fuse_both _ _ _ _ _ _ q1966 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1968 := Oom.fuse_pos _ _ _ _ _ _ q1967 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1965)
   let q1969 := Oom.L q18
   have q1970 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1969 Oom.dotZ))) _ q1968
   have q1971 := Oom.fuse_cancel _ _ _ _ _ _ q1198 q1969 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1972 := Oom.fuse_both _ _ _ _ _ _ q1971 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1973 := Oom.fuse_neg _ _ _ _ _ _ q1972 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1203
   have q1974 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1969 (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q1912) q1973 q1970
   have q1975 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1969 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1976 := Oom.fuse_both _ _ _ _ _ _ q1975 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1977 := Oom.fuse_pos _ _ _ _ _ _ q1976 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1974)
   let q1978 := Oom.L q19
   have q1979 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1978 Oom.dotZ))) _ q1977
   have q1980 := Oom.fuse_cancel _ _ _ _ _ _ q1198 q1978 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1981 := Oom.fuse_both _ _ _ _ _ _ q1980 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1982 := Oom.fuse_neg _ _ _ _ _ _ q1981 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1203
   have q1983 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1978 (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q1911) q1982 q1979
   have q1984 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1978 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1985 := Oom.fuse_both _ _ _ _ _ _ q1984 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1986 := Oom.fuse_pos _ _ _ _ _ _ q1985 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q1983)
   let q1987 := Oom.L q20
   have q1988 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1987 Oom.dotZ))) _ q1986
   have q1989 := Oom.fuse_cancel _ _ _ _ _ _ q1198 q1987 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1990 := Oom.fuse_both _ _ _ _ _ _ q1989 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q1991 := Oom.fuse_neg _ _ _ _ _ _ q1990 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1203
   have q1992 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1987 (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q1910) q1991 q1988
   have q1993 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1987 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q1994 := Oom.fuse_both _ _ _ _ _ _ q1993 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
   have q1995 := Oom.fuse_pos _ _ _ _ _ _ q1994 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1992)
   have q1996 := Oom.fuse_left _ _ _ _ _ _ q63 q1987 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q1997 := Oom.L q21
   have q1998 := Oom.fuse_cancel _ _ _ _ _ _ q1996 q1997 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q1999 := Oom.fuse_both _ _ _ _ _ _ q1998 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2000 := Oom.fuse_neg _ _ _ _ _ _ q1999 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1995
   have q2001 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1997 (Oom.dot (Int.ofNat 1) q1987 Oom.dotZ)))) _ _ (And.right q1909) q2000 (@Oom.FM.Forward.constImp _ _ q1248)
   have q2002 := Oom.fuse_cancel _ _ _ _ _ _ q72 q1997 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2003 := Oom.fuse_both _ _ _ _ _ _ q2002 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2004 := Oom.fuse_pos _ _ _ _ _ _ q2003 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q2001)
   have q2005 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1613 (Oom.dot (Int.ofNat 1) q364 (Oom.dot (Int.ofNat 104) q96 q29))))) _ q2004
   have q2006 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1613 (Oom.dot (Int.ofNat 1) q1625 Oom.dotZ)))) _ _ (And.right q1623) q1908 q2005
   have q2007 := Oom.fuse_pos _ _ _ _ _ _ q1622 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2006)
   have q2008 := Oom.fuse_neg _ _ _ _ _ _ q1618 rfl rfl rfl false false q2007
   have q2009 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1598 (Oom.dot (Int.ofNat 1) q1613 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1612) q2008
   have q2010 := Oom.fuse_pos _ _ _ _ _ _ q1610 rfl rfl rfl true _ q631 (Oom.FM.Forward.toHolds _ _ q2009)
   have q2011 := Oom.fuse_neg _ _ _ _ _ _ q1605 rfl rfl rfl false false q2010
   have q2012 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000020000) (Int.ofNat 1)
   have q2013 := Oom.fuse_left _ _ _ _ _ _ q2012 (Oom.V q28) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2014 := Oom.fuse_cancel _ _ _ _ _ _ q2013 q44 (Int.negSucc 104000000000000000000000000000000000000000000000000019999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2015 := @Eq.refl ℤ (Int.negSucc 104000000000000000000000000000000000000000000000000020000000000000000000000000000000000000005)
   have q2016 := Oom.fuse_both _ _ _ _ _ _ q2014 Oom.dotU (Int.negSucc 5) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000020000000000000000000000000000000000000005) q2015
   have q2017 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 104000000000000000000000000000000000000000000000000020000000000000000000000000000000000000006)
   have q2018 := Oom.fuse_cancel _ _ _ _ _ _ q2017 (Oom.V q28) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2019 := Oom.fuse_both _ _ _ _ _ _ q2018 Oom.dotU (Int.negSucc 104000000000000000000000000000000000000000000000000020000000000000000000000000000000000000005) (Int.ofNat 0) (Int.negSucc 0) q2015
   have q2020 := Oom.fuse_pos _ _ _ _ _ _ q2019 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1758
   have q2021 := Oom.fuse_pos _ _ _ _ _ _ q2016 rfl rfl rfl true _ q2020 q573
   have q2022 := Oom.fuse_both _ _ _ _ _ _ q1747 q44 (Int.negSucc 19999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 104000000000000000000000000000000000000000000000000019999) rfl
   have q2023 := Oom.fuse_cancel _ _ _ _ _ _ q2022 q96 (Int.negSucc 103) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2024 := Oom.fuse_both _ _ _ _ _ _ q2023 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
   have q2025 := Oom.fuse_pos _ _ _ _ _ _ q2024 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2021 q1303
   have q2026 := Oom.fuse_left _ _ _ _ _ _ q677 q96 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q2027 := Oom.fuse_cancel _ _ _ _ _ _ q2026 q364 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2028 := Oom.fuse_both _ _ _ _ _ _ q2027 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
   have q2029 := Oom.fuse_pos _ _ _ _ _ _ q2028 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q2025 q1395
   have q2030 := Oom.fuse_cancel _ _ _ _ _ _ q1587 q1597 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2031 := Oom.fuse_both _ _ _ _ _ _ q2030 Oom.dotU (Int.negSucc 0) (Int.ofNat 5) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
   have q2032 := Oom.fuse_neg _ _ _ _ _ _ q2031 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2029
   have q2033 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1601 q2011 q2032)
   have q2034 := Oom.fuse_cancel _ _ _ _ _ _ q1592 q1597 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2035 := Oom.fuse_both _ _ _ _ _ _ q2034 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2036 := Oom.fuse_pos _ _ _ _ _ _ q2035 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2033
   have q2037 := Oom.fuse_left _ _ _ _ _ _ q1587 q1597 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2038 := Oom.fuse_cancel _ _ _ _ _ _ q2037 q1585 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2039 := Oom.fuse_both _ _ _ _ _ _ q2038 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
   have q2040 := Oom.fuse_neg _ _ _ _ _ _ q2039 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2036
   have q2041 := @Oom.sum_bound (Fin q3) (Fintype.ofFinite (Fin q3)) (fun i => q23)
   have q2042 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1585 (Oom.dot (Int.ofNat 1) q1597 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q2041) q2040
   have q2043 := Oom.fuse_pos _ _ _ _ _ _ q1594 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2042)
   have q2044 := Oom.fuse_neg _ _ _ _ _ _ q1590 rfl rfl rfl false false q2043
   have q2045 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1568 (Oom.dot (Int.ofNat 1) q1585 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q24 _ (@Oom.eq_le q24 _ rfl)) q2044
   let q2047 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q25) q368)
   have q2055 := Oom.fuse_left _ _ _ _ _ _ q1000 q1516 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2056 := Oom.fuse_cancel _ _ _ _ _ _ q2055 (Oom.L q25) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2057 := Oom.fuse_both _ _ _ _ _ _ q2056 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q2059 := Oom.fuse_left _ _ _ _ _ _ q1000 q1568 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2060 := Oom.fuse_cancel _ _ _ _ _ _ q2059 (Oom.L q25) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2061 := Oom.fuse_both _ _ _ _ _ _ q2060 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
   have q2064 := fun (q2046 : Oom.Miss true q1165 → Oom.Miss true q2047 → False) (q2048 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q25) (Oom.dot (Int.ofNat 1) q1516 Oom.dotZ))) → Oom.Miss false (Oom.dot
     (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q25) (Oom.dot (Int.ofNat 1) q1568 Oom.dotZ))) → False) (q2049 : Oom.Miss true q1165) (q2050 : Oom.Miss true q1519) (q2051 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
     (Int.ofNat 1) q1568 q368))) => have q2053 := (fun (q2052 : Oom.Miss true q2047) => q2046 q2049 q2052 :); have q2063 := (fun (q2054 : Oom.Holds true q2047) => have q2058 := (Oom.fuse_pos _ _ _ _ _ _ q2057 (@Eq.refl Bool true)
     (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2050 q2054 :); have q2062 := (Oom.fuse_pos _ _ _ _ _ _ q2061 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2051 q2054 :); (q2048 q2058 q2062 :) :);
     (Oom.pivot _ _ q2053 q2063 :)
   let q2066 := Oom.L q26
   let q2067 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2066 q368)
   have q2073 := Oom.fuse_left _ _ _ _ _ _ q1000 q1162 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2074 := Oom.fuse_cancel _ _ _ _ _ _ q2073 q2066 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2075 := Oom.fuse_both _ _ _ _ _ _ q2074 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2077 := Oom.fuse_left _ _ _ _ _ _ q1000 (Oom.L q25) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2078 := Oom.fuse_cancel _ _ _ _ _ _ q2077 q2066 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2079 := Oom.fuse_both _ _ _ _ _ _ q2078 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2083 := fun (q2065 : Oom.Miss true q2067 → False) (q2068 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q2066 (Oom.dot (Int.ofNat 1) q1162 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU
     (Oom.dot (Int.negSucc 0) q2066 (Oom.dot (Int.ofNat 1) (Oom.L q25) Oom.dotZ))) → False) (q2069 : Oom.Miss true q1165) (q2070 : Oom.Miss true q2047) => have q2081 := (fun (q2072 : Oom.Holds true q2067) =>
     have q2076 := (Oom.fuse_pos _ _ _ _ _ _ q2075 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2069 q2072 :); have q2080 := (Oom.fuse_pos _ _ _ _ _ _ q2079 (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) false _ q2070 q2072 :); (q2068 q2076 q2080 :) :); (Oom.pivot _ _ (fun (q2071 : Oom.Miss true q2067) => q2065 q2071) q2081 :)
   let q2085 := Oom.L q2
   have q2088 := Oom.fuse_right _ _ _ _ _ _ q63 (Oom.V q28) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2089 := Oom.fuse_right _ _ _ _ _ _ q2088 q44 (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 10000000000000000000000000000000000000000) rfl
   have q2090 := Oom.fuse_right _ _ _ _ _ _ q2089 q96 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q2091 := Oom.fuse_right _ _ _ _ _ _ q2090 q364 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2092 := Oom.fuse_left _ _ _ _ _ _ q2091 q2085 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2093 := Oom.fuse_cancel _ _ _ _ _ _ q2092 q2066 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2094 := Oom.fuse_both _ _ _ _ _ _ q2093 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2095 := Oom.fuse_cancel _ _ _ _ _ _ q72 (Oom.V q28) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2096 := Oom.fuse_cancel _ _ _ _ _ _ q2095 q44 (Int.ofNat 10000000000000000000000000000000000000000) (Int.negSucc 9999999999999999999999999999999999999999) rfl
   have q2097 := Oom.fuse_cancel _ _ _ _ _ _ q2096 q96 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q2098 := Oom.fuse_cancel _ _ _ _ _ _ q2097 q364 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2099 := Oom.fuse_cancel _ _ _ _ _ _ q2098 q2085 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2100 := Oom.fuse_both _ _ _ _ _ _ q2099 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q2102 := Oom.L (c.S ^ shield 10000)
   let q2103 := Oom.L (Focus.hop f)
   have q2107 := fun (q2101 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2085 (Oom.dot (Int.negSucc 0) q2102 (Oom.dot (Int.negSucc 0) q2103 Oom.dotZ))))) (q2104 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q2103 Oom.dotZ))) (q2105 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q2102 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2085 _ _ _
     (@Oom.Order.step _ _ q2103 q2102 _ _ rfl) rfl) q2101) q2104 q2105
   have q2108 := Oom.fuse_left _ _ _ _ _ _ q2091 q2103 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2109 := Oom.fuse_left _ _ _ _ _ _ q2108 q2102 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2110 := Oom.fuse_cancel _ _ _ _ _ _ q2109 q2085 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2111 := Oom.fuse_both _ _ _ _ _ _ q2110 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2112 := Oom.fuse_cancel _ _ _ _ _ _ q207 q44 (Int.ofNat 10000000000000000000000000000000000000000) (Int.negSucc 9999999999999999999999999999999999999999) rfl
   have q2113 := Oom.fuse_left _ _ _ _ _ _ q2112 q96 (Int.ofNat 104) (Int.ofNat 104) rfl
   have q2114 := Oom.fuse_left _ _ _ _ _ _ q2113 q364 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2115 := Oom.fuse_left _ _ _ _ _ _ q2114 q2103 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2116 := Oom.fuse_cancel _ _ _ _ _ _ q2115 q2102 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2117 := Oom.fuse_both _ _ _ _ _ _ q2116 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2118 := Oom.fuse_cancel _ _ _ _ _ _ q2095 q96 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q2119 := Oom.fuse_cancel _ _ _ _ _ _ q2118 q364 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2120 := Oom.fuse_cancel _ _ _ _ _ _ q2119 q2103 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2121 := Oom.fuse_both _ _ _ _ _ _ q2120 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q2123 := Oom.L (f.b * f.w)
   have q2124 := Oom.eq_le _ (Focus.hop f) (@Eq.refl ℕ (f.b * f.w))
   have q2126 := fun (q2122 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2103 (Oom.dot (Int.negSucc 0) q2123 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q2124 (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q2123 q2103 _ _ rfl) q2122)
   have q2127 := Oom.fuse_right _ _ _ _ _ _ q2088 q96 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q2128 := Oom.fuse_right _ _ _ _ _ _ q2127 q364 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2129 := Oom.fuse_left _ _ _ _ _ _ q2128 q2123 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2130 := Oom.fuse_cancel _ _ _ _ _ _ q2129 q2103 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2131 := Oom.fuse_both _ _ _ _ _ _ q2130 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2136 := fun (q2132 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2123 (Oom.dot (Int.negSucc 0) q1402 (Oom.dot (Int.negSucc 0) (Oom.L f.b) Oom.dotZ))))) (q2133 : Oom.Miss false (Oom.dot
     (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L f.b) Oom.dotZ))) (q2134 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1402 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q2123 _ _ _ (@Oom.Order.step _ _ _ q1402 _ _ rfl) rfl) q2132) q2133 q2134
   have q2137 := Oom.fuse_left _ _ _ _ _ _ q2127 (Oom.L f.b) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2138 := Oom.fuse_right _ _ _ _ _ _ q2137 q364 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q2139 := Oom.fuse_left _ _ _ _ _ _ q2138 q1402 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2140 := Oom.fuse_cancel _ _ _ _ _ _ q2139 q2123 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2141 := Oom.fuse_both _ _ _ _ _ _ q2140 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2142 := Oom.fuse_cancel _ _ _ _ _ _ q207 q96 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q2143 := Oom.fuse_left _ _ _ _ _ _ q2142 (Oom.L f.b) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2144 := Oom.fuse_cancel _ _ _ _ _ _ q2143 q364 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2145 := Oom.fuse_cancel _ _ _ _ _ _ q2144 q1402 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2146 := Oom.fuse_both _ _ _ _ _ _ q2145 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2149 := fun (q2147 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L f.b) (Oom.dot (Int.negSucc 0) q703 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.b_eq c f)))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q703 _ _ _ rfl) q2147)
   have q2150 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ f.d :))
   have q2152 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@Focus.binary c f))
   have q2154 := fun (q2151 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V f.d) q32))) => Oom.Laws.V_le _ _ q2152 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ q32 rfl) q2151)
   have q2155 := Oom.fuse_cancel _ _ _ _ _ _ q2095 (Oom.V f.d) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2156 := Oom.fuse_both _ _ _ _ _ _ q2155 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2157 := Oom.fuse_pos _ _ _ _ _ _ q2156 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2154)
   have q2158 := Oom.fuse_left _ _ _ _ _ _ q2088 (Oom.V f.d) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2159 := Oom.fuse_cancel _ _ _ _ _ _ q2158 q703 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2160 := Oom.fuse_both _ _ _ _ _ _ q2159 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2161 := Oom.fuse_neg _ _ _ _ _ _ q2160 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2157
   have q2162 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q703 (Oom.dot (Int.negSucc 0) (Oom.V f.d) Oom.dotZ)))) _ q2150 q2161
   have q2163 := Oom.fuse_cancel _ _ _ _ _ _ q2095 q703 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2164 := Oom.fuse_both _ _ _ _ _ _ q2163 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2165 := Oom.fuse_pos _ _ _ _ _ _ q2164 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2162)
   have q2166 := Oom.fuse_left _ _ _ _ _ _ q2088 q703 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2167 := Oom.fuse_cancel _ _ _ _ _ _ q2166 (Oom.L f.b) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2168 := Oom.fuse_both _ _ _ _ _ _ q2167 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2169 := Oom.fuse_neg _ _ _ _ _ _ q2168 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2165
   have q2170 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2149 q2169)
   have q2171 := Oom.fuse_cancel _ _ _ _ _ _ q2095 (Oom.L f.b) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2172 := Oom.fuse_both _ _ _ _ _ _ q2171 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2173 := Oom.fuse_pos _ _ _ _ _ _ q2172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2170
   have q2176 := fun (q2174 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1402 q1341))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (@Focus.w_eq c f))) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q1338 q1402 _ q1341 rfl) q2174)
   have q2177 := Oom.fuse_right _ _ _ _ _ _ q63 q96 (Int.negSucc 103) (Int.ofNat 104) rfl
   have q2178 := Oom.fuse_right _ _ _ _ _ _ q2177 q364 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2179 := Oom.fuse_left _ _ _ _ _ _ q2178 q1338 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2180 := Oom.fuse_cancel _ _ _ _ _ _ q2179 q1402 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2181 := Oom.fuse_both _ _ _ _ _ _ q2180 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2182 := Oom.fuse_cancel _ _ _ _ _ _ q72 q96 (Int.ofNat 104) (Int.negSucc 103) rfl
   have q2183 := Oom.fuse_cancel _ _ _ _ _ _ q2182 q364 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2184 := Oom.fuse_cancel _ _ _ _ _ _ q2183 q1338 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2185 := Oom.fuse_both _ _ _ _ _ _ q2184 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2190 := fun (q2186 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1338 (Oom.dot (Int.negSucc 0) q1339 (Oom.dot (Int.negSucc 0) q423 Oom.dotZ))))) (q2187 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
     (Oom.dot (Int.negSucc 0) q423 Oom.dotZ))) (q2188 : Oom.Miss false q1387) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1338 _ _ _ (@Oom.Order.step _ _ q423 q1339 _ _ rfl) rfl) q2186) q2187 q2188
   have q2191 := Oom.fuse_left _ _ _ _ _ _ q2178 q423 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2192 := Oom.fuse_left _ _ _ _ _ _ q2191 q1339 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2193 := Oom.fuse_cancel _ _ _ _ _ _ q2192 q1338 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2194 := Oom.fuse_both _ _ _ _ _ _ q2193 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2195 := Oom.fuse_left _ _ _ _ _ _ q2182 q364 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2196 := Oom.fuse_left _ _ _ _ _ _ q2195 q423 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2197 := Oom.fuse_cancel _ _ _ _ _ _ q2196 q1339 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2198 := Oom.fuse_both _ _ _ _ _ _ q2197 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2201 := fun (q2199 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q423 (Oom.dot (Int.negSucc 0) (Oom.L q28) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q2152 (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ _ q423 _ _ rfl) q2199)
   have q2202 := Oom.fuse_right _ _ _ _ _ _ q63 q364 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2203 := Oom.fuse_left _ _ _ _ _ _ q2202 (Oom.L q28) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2204 := Oom.fuse_cancel _ _ _ _ _ _ q2203 q423 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2205 := Oom.fuse_both _ _ _ _ _ _ q2204 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2206 := Oom.fuse_cancel _ _ _ _ _ _ q72 q364 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q2207 := Oom.fuse_cancel _ _ _ _ _ _ q2206 (Oom.L q28) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2208 := Oom.fuse_both _ _ _ _ _ _ q2207 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2209 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q28) (Oom.dot (Int.negSucc 0) q364 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ q28))
   have q2210 := Oom.fuse_pos _ _ _ _ _ _ q2208 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2209
   have q2211 := Oom.fuse_neg _ _ _ _ _ _ q2205 rfl rfl rfl false false q2210
   have q2212 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2201 q2211)
   have q2213 := Oom.fuse_cancel _ _ _ _ _ _ q2206 q423 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2214 := Oom.fuse_both _ _ _ _ _ _ q2213 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2215 := Oom.fuse_pos _ _ _ _ _ _ q2214 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2212
   have q2216 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ shield 104 :)) _ (shield_eq 104) (@Eq.refl Bool true)
   have q2217 := Oom.fuse_right _ _ _ _ _ _ q1353 q96 (Int.negSucc 103) (Int.ofNat 1) rfl
   have q2218 := Oom.fuse_left _ _ _ _ _ _ q2217 q392 (Int.negSucc 103) (Int.negSucc 0) rfl
   have q2219 := Oom.fuse_cancel _ _ _ _ _ _ q2218 q1339 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q2220 := Oom.fuse_both _ _ _ _ _ _ q2219 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2221 := Oom.fuse_neg _ _ _ _ _ _ q2220 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ q393 _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q415 q392 _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0)))
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ q393 (Oom.FM.Forward.lift1 _ _ q410 q421)))
   have q2222 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1339 (Oom.dot (Int.negSucc 103) q392 Oom.dotZ)))) _ q2216 q2221
   have q2223 := Oom.fuse_pos _ _ _ _ _ _ q2198 rfl rfl rfl true _ q2215 (Oom.FM.Forward.toHolds _ _ q2222)
   have q2224 := Oom.fuse_neg _ _ _ _ _ _ q2194 rfl rfl rfl false false q2223
   have q2225 := Oom.fuse_right _ _ _ _ _ _ q72 q364 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2226 := Oom.fuse_cancel _ _ _ _ _ _ q2225 q423 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2227 := Oom.fuse_both _ _ _ _ _ _ q2226 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2228 := Oom.fuse_both _ _ _ _ _ _ q445 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2229 := Oom.fuse_pos _ _ _ _ _ _ q2228 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1395
   have q2230 := Oom.fuse_pos _ _ _ _ _ _ q2227 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2229 q2212
   let q2231 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1338 (Oom.dot (Int.negSucc 0) q364 (Oom.dot (Int.negSucc 103) q96 Oom.dotZ)))
   have q2232 := Oom.FM.Forward.constImp (Oom.Miss false q2231) _ q2230
   have q2233 := Oom.fuse_right _ _ _ _ _ _ q72 q96 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q2234 := Oom.fuse_cancel _ _ _ _ _ _ q2233 q1339 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2235 := Oom.fuse_both _ _ _ _ _ _ q2234 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2236 := Oom.fuse_pos _ _ _ _ _ _ q1378 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q573
   have q2237 := Oom.fuse_pos _ _ _ _ _ _ q1382 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2236 q1303
   have q2238 := Oom.fuse_pos _ _ _ _ _ _ q2235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2237 (Oom.FM.Forward.toHolds _ _ q2222)
   have q2239 := Oom.FM.Forward.constImp (Oom.Miss false q2231) _ q2238
   have q2240 := Oom.FM.Forward.lift3 _ _ _ _ q2190 q2224 q2232 q2239
   have q2241 := Oom.fuse_pos _ _ _ _ _ _ q2185 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2240)
   have q2242 := Oom.fuse_neg _ _ _ _ _ _ q2181 rfl rfl rfl false false q2241
   have q2243 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2176 q2242)
   have q2244 := Oom.fuse_pos _ _ _ _ _ _ q2146 rfl rfl rfl true _ q2173 q2243
   have q2245 := Oom.fuse_neg _ _ _ _ _ _ q2141 rfl rfl rfl false false q2244
   let q2246 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2123 (Oom.dot (Int.negSucc 0) q364 (Oom.dot (Int.negSucc 103) q96 q32)))
   have q2247 := Oom.fuse_cancel _ _ _ _ _ _ q997 (Oom.L f.b) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2248 := Oom.fuse_both _ _ _ _ _ _ q2247 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q2249 := Oom.fuse_pos _ _ _ _ _ _ q1684 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1758
   have q2250 := Oom.fuse_pos _ _ _ _ _ _ q2248 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2249 q2170
   have q2251 := Oom.FM.Forward.constImp (Oom.Miss false q2246) _ q2250
   have q2252 := Oom.fuse_right _ _ _ _ _ _ q2233 q364 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2253 := Oom.fuse_cancel _ _ _ _ _ _ q2252 q1402 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2254 := Oom.fuse_both _ _ _ _ _ _ q2253 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2255 := Oom.fuse_pos _ _ _ _ _ _ q1394 rfl rfl rfl false _ q2237 q1395
   have q2256 := Oom.fuse_pos _ _ _ _ _ _ q2254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2255 q2243
   have q2257 := Oom.FM.Forward.constImp (Oom.Miss false q2246) _ q2256
   have q2258 := Oom.FM.Forward.lift3 _ _ _ _ q2136 q2245 q2251 q2257
   have q2259 := Oom.fuse_cancel _ _ _ _ _ _ q2119 q2123 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2260 := Oom.fuse_both _ _ _ _ _ _ q2259 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2261 := Oom.fuse_pos _ _ _ _ _ _ q2260 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2258)
   have q2262 := Oom.fuse_neg _ _ _ _ _ _ q2131 rfl rfl rfl false false q2261
   have q2263 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2126 q2262)
   have q2264 := Oom.fuse_pos _ _ _ _ _ _ q2121 rfl rfl rfl true _ Oom.miss_zero q2263
   have q2265 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.S ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
   have q2266 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
   have q2267 := Oom.fuse_right _ _ _ _ _ _ q2266 q44 (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
   have q2268 := Oom.fuse_left _ _ _ _ _ _ q2267 (Oom.L c.S) (Int.negSucc 9999) (Int.negSucc 0) rfl
   have q2269 := Oom.fuse_cancel _ _ _ _ _ _ q2268 q2102 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2270 := Oom.fuse_both _ _ _ _ _ _ q2269 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q2273 := fun (q2271 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.S) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dS)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
     (Scale.S_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q2271)
   have q2274 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dS :))
   have q2275 := Oom.fuse_left _ _ _ _ _ _ q128 (Oom.V c.dS) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2276 := Oom.fuse_cancel _ _ _ _ _ _ q2275 (Oom.L (2 ^ c.dS) :) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2277 := Oom.fuse_both _ _ _ _ _ _ q2276 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2278 := Oom.fuse_neg _ _ _ _ _ _ q2277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q163
   have q2279 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dS)) (Oom.dot (Int.negSucc 0) (Oom.V c.dS) Oom.dotZ))) :) _ q2274 q2278
   have q2280 := Oom.fuse_cancel _ _ _ _ _ _ q155 (Oom.L (2 ^ c.dS) :) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2281 := Oom.fuse_both _ _ _ _ _ _ q2280 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2282 := Oom.fuse_pos _ _ _ _ _ _ q2281 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2279)
   have q2283 := Oom.fuse_left _ _ _ _ _ _ q128 (Oom.L (2 ^ c.dS) :) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2284 := Oom.fuse_cancel _ _ _ _ _ _ q2283 (Oom.L c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2285 := Oom.fuse_both _ _ _ _ _ _ q2284 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2286 := Oom.fuse_neg _ _ _ _ _ _ q2285 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q2282
   have q2287 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q2273 q2286)
   have q2288 := Oom.fuse_cancel _ _ _ _ _ _ q155 (Oom.L c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2289 := Oom.fuse_both _ _ _ _ _ _ q2288 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q2290 := Oom.fuse_pos _ _ _ _ _ _ q2289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q2287
   have q2291 := Oom.fuse_neg _ _ _ _ _ _ q2270 rfl rfl rfl false false q2290
   have q2292 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2102 (Oom.dot (Int.negSucc 9999) (Oom.L c.S) Oom.dotZ)))) _ q2265 q2291
   have q2293 := Oom.fuse_pos _ _ _ _ _ _ q2117 rfl rfl rfl true _ q2264 (Oom.FM.Forward.toHolds _ _ q2292)
   have q2294 := Oom.fuse_neg _ _ _ _ _ _ q2111 rfl rfl rfl false false q2293
   have q2295 := Oom.fuse_right _ _ _ _ _ _ q997 q96 (Int.negSucc 103) (Int.negSucc 103) rfl
   have q2296 := Oom.fuse_right _ _ _ _ _ _ q2295 q364 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q2297 := Oom.fuse_cancel _ _ _ _ _ _ q2296 q2103 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2298 := Oom.fuse_both _ _ _ _ _ _ q2297 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2299 := Oom.fuse_pos _ _ _ _ _ _ q1757 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q1758
   have q2300 := Oom.fuse_pos _ _ _ _ _ _ q1754 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2299 q573
   have q2301 := Oom.fuse_pos _ _ _ _ _ _ q1750 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2300 q1303
   have q2302 := Oom.fuse_pos _ _ _ _ _ _ q1764 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2301 q1395
   have q2303 := Oom.fuse_pos _ _ _ _ _ _ q2298 rfl rfl rfl false _ q2302 q2263
   let q2304 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2085 q368)
   have q2305 := Oom.FM.Forward.constImp (Oom.Miss false q2304) _ q2303
   have q2306 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q2307 := Oom.fuse_cancel _ _ _ _ _ _ q2306 q44 (Int.negSucc 9999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q2308 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q2309 := Oom.fuse_both _ _ _ _ _ _ q2307 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q2308
   have q2310 := Oom.fuse_pos _ _ _ _ _ _ q2309 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q573
   have q2311 := Oom.fuse_right _ _ _ _ _ _ q72 q44 (Int.negSucc 9999999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999) rfl
   have q2312 := Oom.fuse_cancel _ _ _ _ _ _ q2311 q2102 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q2313 := Oom.fuse_both _ _ _ _ _ _ q2312 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q2314 := Oom.fuse_pos _ _ _ _ _ _ q2313 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q2310 (Oom.FM.Forward.toHolds _ _ q2292)
   have q2315 := Oom.FM.Forward.constImp (Oom.Miss false q2304) _ q2314
   have q2316 := Oom.FM.Forward.lift3 _ _ _ _ q2107 q2294 q2305 q2315
   have q2317 := Oom.fuse_pos _ _ _ _ _ _ q2100 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q2316)
   have q2318 := Oom.fuse_neg _ _ _ _ _ _ q2094 rfl rfl rfl true true q2317
   have q2319 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q26))
   have q2321 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q25))
   have q2326 := fun (q2323 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1498 (Oom.dot (Int.ofNat 1) q1479 q1141)))) (q2324 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1498 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q479 q1478 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1498 _ _ _ (@Oom.Order.step _ _ q480 q1479 _ q1141 rfl) rfl) q2323) q2324
   have q2328 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1478))
   have q2333 := fun (q2330 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1138 (Oom.dot (Int.ofNat 1) q1115 q1141)))) (q2331 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q1138 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q479 q1114 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1138 _ _ _ (@Oom.Order.step _ _ q480 q1115 _ q1141 rfl) rfl) q2330) q2331
   have q2335 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q1114))
   have q2337 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 q474 + Nat.clog 2 q685))
   have q2339 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q983))
   have q2346 := fun (q1 : Nat.lt q2 q26) => have q2087 := (fun (q2084 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q2066 (Oom.dot (Int.negSucc 0) q2085 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q2085 q2066 _ _ rfl) q2084) :); have q2320 := (Oom.combine _ _ _ q2083 (Oom.FM.Forward.lift1 _ _ q2087 q2318) q2319 :); have q2322 := (Oom.combine _ _ _ q1584 q2045
     (Oom.combine _ _ _ q2064 q2320 q2321) :); have q2327 := (Oom.combine _ _ _ q1514 (Oom.combine _ _ _ q1531 q1566 q2322) q2326 :); have q2329 := (Oom.combine _ _ _ q1277 q1476 (Oom.combine _ _ _ q1496 q2327 q2328) :);
     have q2334 := (Oom.combine _ _ _ q1160 (Oom.combine _ _ _ q1179 q1255 q2329) q2333 :); have q2336 := (Oom.combine _ _ _ q1100 q1112 (Oom.combine _ _ _ q1136 q2334 q2335) :); have q2338 := (Oom.combine _ _ _ q1051 q1056
     (Oom.combine _ _ _ q1079 q2336 (And.left q2337)) :); have q2340 := (Oom.combine _ _ _ q1011 (Oom.combine _ _ _ q1030 q1035 q2338) q2339 :); have q2341 := (Oom.combine _ _ _ q796 q932 (Oom.combine _ _ _ q953 q981 q2340) :);
     have q2342 := (Oom.combine _ _ _ q509 (Oom.FM.Forward.lift2 _ _ _ q515 q759 q771) q2341 :); have q2343 := (Oom.combine _ _ _ q390 q452 (Oom.combine _ _ _ q472 q2342 q1312) :); have q2344 := (Oom.combine _ _ _ q362
     (Oom.FM.Forward.lift1 _ _ q115 q170) q2343 :); have q2345 := (Oom.combine _ _ _ q331 (Oom.FM.Forward.lift1 _ _ q62 q94) q2344 :); (Oom.combine _ _ _ q42 q294 q2345 :)
   exact Nat.le_of_not_gt q2346)

lemma uses_post (a : Map f) (S R : Words f) (live : Batch c → Prop) :
    uses (post f a S R live) = pop live := by
  simp [uses, post]

lemma pass_post (a : Equiv.Perm (Address f)) (S R : Words f) (live : Batch c → Prop)
    (off : ∀ p, ¬ live (a p).1 → S (a p) = R p) :
    Pass (post f a S R live) ↔ ∀ p, S (a p) = R p := by
  let u := matchColor Prod.fst (fun p => (a p).1)
  let tag (j) (i) := (a (u (j, i))).2
  have fst p : (a (u p)).1 = p.1 := by
    apply matchColor_eq Prod.fst (fun p => (a p).1) _ p
    intro z
    exact (Nat.card_congr (a.subtypeEquiv (fun _ => Iff.rfl))).symm
  have eq (j i) : a (u (j, i)) = (j, tag j i) := Prod.ext (fst _) rfl
  have bij j : Function.Bijective (tag j) := by
    rw [Finite.injective_iff_bijective.symm]
    intro i k e
    have : (j, i) = (j, k) := u.injective (a.injective (by rw [eq, eq, e]))
    exact congrArg Prod.snd this
  rw [Pass, ← u.forall_congr_right, Prod.forall]
  refine forall_congr' fun j => ?_
  simp only [post]
  split
  · rw [good_some]
    change Function.Bijective (tag j) ∧
      (∀ i, S (j, tag j i) = R (u (j, i))) ↔ _
    simp only [bij, eq, true_and]
  · exact iff_of_true good_none (fun i => off _ (by rw [fst]; exact ‹¬ live j›))

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Mail
