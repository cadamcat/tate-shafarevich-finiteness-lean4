-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.HeckeWeil.Flats.Wire

/-! # A simple padded encoding into any sufficiently long code -/

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.HeckeWeil.Flats

open scoped Classical
open Finset

variable {n : ℕ} {α : Type} [Bus α] [Finite (Pin α)] (h : width α ≤ n)

/-- Zero-pad the standard bit presentation of a bus. -/
def enc (_h : width α ≤ n) (a : α) : Bits n := fun i =>
  if hi : i.val < width α then send a ((Finite.equivFin (Pin α)).symm ⟨i.val, hi⟩)
  else false

/-- Its partial inverse, rejecting non-codewords. -/
def dec (u : Bits n) : Option α :=
  let b : Pin α → Bool := fun q => u ((Finite.equivFin (Pin α) q).castLE h)
  let z := decode? α b
  if hz : z.isSome then
    if enc h (z.get hz) = u then z else none
  else none

@[simp] theorem dec_enc (a : α) : dec h (enc h a) = some a := by
  have g : decode? α (fun q => enc h a ((Finite.equivFin (Pin α) q).castLE h)) =
      some a := (decode_eq ..).mpr <| by
        funext p
        let j := Finite.equivFin (Pin α) p
        have hp : (j.castLE h).val < width α := j.isLt
        unfold enc
        erw [dif_pos hp]
        change send a ((Finite.equivFin (Pin α)).symm j) = send a p
        exact congrArg (send a) (Equiv.symm_apply_apply _ _)
  simp [dec, g]

theorem dec_eq {u : Bits n} {a : α} : dec h u = some a ↔ u = enc h a := by
  refine ⟨?_, fun e => e ▸ dec_enc ..⟩
  simp only [dec]; generalize decode? α _ = z
  cases z <;> simp
  rintro e rfl; exact e.symm

theorem enc_injective : Function.Injective (enc h) :=
  fun _ _ e => Option.some.inj (by simpa using congrArg (dec h) e)

theorem Gates.enc_zero : Gates (enc h) 0 := by
  unfold enc
  (suffices q0 : (tally fun (i : Fin n) => if h : i.val < width α then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)) ≤ OfNat.ofNat (nat_lit 0) from (by
      rename_i qi1 qi2
      set_option backward.isDefEq.respectTransparency false in
      have q3 := @Cost.send_wire _ _ _ _ _ (fun s => s) (@Cost.own α qi1)
      have q7 := @Cost.const α Bool instBusBool (Deck.own α) false
      have q9 := fun (q1 : Fin n) => have q5 := (fun (q2 : q1.val < width α) => Cost.eval q3 (DFunLike.coe (Equiv.symm (Finite.equivFin (Pin α))) ⟨q1.val, q2⟩) :); (Cost.staticD _ _ _ _ _ q5 (fun (q6 : ¬q1.val < width α) => q7) :)
      have q10 := @Cost.lam _ _ _ (@Finite.of_fintype (Fin n) (Fin.fintype n)) _ _ _ _ q9
      exact Cost.le q10 q0)); (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1 _
                               have q2 := @Finite.of_fintype (Fin n) (Fin.fintype n)
                               let q3 := tally fun (i : Fin n) => if h : i.val < width α then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)
                               have q4 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                               let q5 := @Oom.L (@Finset.sum (Fin n) ℕ _ (@univ (Fin n) (Fintype.ofFinite (Fin n))) (fun i => if h : i.val < width α then 0 else 0))
                               have q6 := Oom.fuse_left _ _ _ _ _ _ q4 q5 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q7 := Oom.fuse_cancel _ _ _ _ _ _ q6 (Oom.L q3) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                               have q8 := Oom.fuse_both _ _ _ _ _ _ q7 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               let q9 := peak fun (i : Fin n) => if h : i.val < width α then OfNat.ofNat (nat_lit 0) else OfNat.ofNat (nat_lit 0)
                               have q10 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card (Fin n) * q9))
                               have q18 := fun (q11 : Fin n) => have q12 := (@dite_up (q11.val < width α) (Nat.decLt q11.val (width α)) (fun h => 0) (fun h => 0) :); have q14 := (fun (q13 : PLift (q11.val < width α)) => Nat.le_refl 0 :);
                                 have q16 := (fun (q15 : PLift ¬q11.val < width α) => Nat.le_refl 0 :); have q17 := (Oom.Push.maxi _ _ _ _ (peak_le q14) (peak_le q16) :); (Nat.le_trans q12 q17 :)
                               have q19 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                               have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q21 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                               have q22 := Oom.fuse_pos _ _ _ _ _ _ q21 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                               have q23 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q24 := Oom.fuse_cancel _ _ _ _ _ _ q23 (Oom.L (max 0 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q25 := Oom.fuse_both _ _ _ _ _ _ q24 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q26 := Oom.fuse_neg _ _ _ _ _ _ q25 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q22
                               have q27 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (max 0 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) (Oom.Miss false (Oom.dot
                                 (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (max 0 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ (Oom.Laws.L_max_up _ _ _ (@Eq.refl ℕ (max 0 0))) q26 q26
                               have q28 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L (max 0 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                               have q30 := Oom.fuse_pos _ _ _ _ _ _ q29 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q27)
                               have q31 := Oom.fuse_left _ _ _ _ _ _ q4 (Oom.L (max 0 0)) (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 (Oom.L q9) (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q34 := Oom.fuse_neg _ _ _ _ _ _ q33 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q30
                               have q35 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q9) (Oom.dot (Int.ofNat 1) (Oom.L (max 0 0)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                                 (peak_le q18)) q34
                               have q36 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L q9) (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q37 := Oom.fuse_both _ _ _ _ _ _ q36 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q38 := Oom.fuse_pos _ _ _ _ _ _ q37 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q35)
                               let q39 := Oom.L (Nat.card (Fin n) * q9)
                               let q40 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q39 Oom.dotZ)
                               have q41 := Oom.FM.Forward.constImp (Oom.Miss false q40) _ q38
                               have q42 := Oom.FM.Forward.lift2 (Oom.Miss false q40) _ _ (And.right (And.right q10)) (@Oom.FM.Forward.trivialImp _) q41
                               have q43 := Oom.fuse_cancel _ _ _ _ _ _ q19 q39 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                               have q45 := Oom.fuse_pos _ _ _ _ _ _ q44 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q42)
                               have q46 := Oom.fuse_left _ _ _ _ _ _ q4 q39 (Int.ofNat 1) (Int.ofNat 1) rfl
                               have q47 := Oom.fuse_cancel _ _ _ _ _ _ q46 q5 (Int.negSucc 0) (Int.negSucc 0) rfl
                               have q48 := Oom.fuse_both _ _ _ _ _ _ q47 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                               have q49 := Oom.fuse_neg _ _ _ _ _ _ q48 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q45
                               have q50 := @Oom.sum_bound (Fin n) (Fintype.ofFinite (Fin n)) (fun i => if h : i.val < width α then 0 else 0)
                               have q51 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q5 (Oom.dot (Int.ofNat 1) q39 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q50) q49
                               have q52 := Oom.fuse_cancel _ _ _ _ _ _ q19 q5 (Int.ofNat 1) (Int.negSucc 0) rfl
                               have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                               have q54 := Oom.fuse_pos _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q51)
                               have q55 := Oom.fuse_neg _ _ _ _ _ _ q8 rfl rfl rfl false false q54
                               have q57 := Oom.fuse_cancel _ _ _ _ _ _ q19 (Oom.L q3) (Int.negSucc 0) (Int.ofNat 1) rfl
                               have q58 := Oom.fuse_both _ _ _ _ _ _ q57 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                               have q61 := fun (q1 : Nat.lt 0 q3) => have q56 := (Oom.FM.Forward.toHolds _ _ (And.right (Oom.Laws.L_ltRow _ _ q1)) :); have q59 := (Oom.fuse_pos _ _ _ _ _ _ q58 (@Eq.refl Bool true) (@Eq.refl Bool true)
                                 (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q56 :);
                                 (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q3) (Oom.dot (Int.ofNat 1) q5 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q3 _ (@Oom.eq_le q3 _ rfl)) q55 q59 :)
                               exact Nat.le_of_not_gt q61)

theorem Gates.dec_bound [Ready α] :
    Gates (dec h) (2 ^ 24 * (1 + n)) := by
  unfold dec; (suffices q0 : (tally fun (i : Pin α) => OfNat.ofNat (nat_lit 0)) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2048) * (OfNat.ofNat (nat_lit 1) + width α) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat
                 (nat_lit 0) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 2) * width (Bits n) + (OfNat.ofNat (nat_lit 0) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * width
                 (Option α) + OfNat.ofNat (nat_lit 0)) + OfNat.ofNat (nat_lit 4) * width (Option α))) ≤ OfNat.ofNat (nat_lit 2) ^ OfNat.ofNat (nat_lit 24) * (OfNat.ofNat (nat_lit 1) + n) from (by
                  rename_i qi1 qi2 qi3
                  set_option backward.isDefEq.respectTransparency false in
                  have q3 := fun (q1 : Pin α) => @Cost.eval _ _ _ _ _ _ (fun s => s) (@Cost.own (Bits n) instBusForall) (Fin.castLE h (DFunLike.coe (Finite.equivFin (Pin α)) q1))
                  have q6 := fun (q4 : { s : Bits n // Option.isSome ((fun (s : Bits n) => decode? α ((fun (s : Bits n) (q : Pin α) => s (Fin.castLE h (DFunLike.coe (Finite.equivFin (Pin α)) q))) s)) s) = true }) => @Subtype.property
                    (Bits n) (fun (s : Bits n) => Option.isSome ((fun (s : Bits n) => decode? α ((fun (s : Bits n) (q : Pin α) => s (Fin.castLE h (DFunLike.coe (Finite.equivFin (Pin α)) q))) s)) s) = true) q4
                  have q7 := @Cost.last (Bits n) (Option α) instBusOption (Deck.add (Deck.own (Bits n)) fun s q => s (Fin.castLE h (DFunLike.coe (Finite.equivFin (Pin α)) q))) (fun s => decode? α ((fun s q => s (Fin.castLE h (DFunLike.coe
                    (Finite.equivFin (Pin α)) q))) s))
                  have q8 := @Cost.pull_zero _ ({ s : Bits n // Option.isSome ((fun (s : Bits n) => decode? α ((fun (s : Bits n) (q : Pin α) => s (Fin.castLE h (DFunLike.coe (Finite.equivFin
                                                    (Pin α)) q))) s)) s) = true }) _ _ _ _ q7 Subtype.val
                  have q9 := Cost.map (Cost.get q6 q8) (@enc_zero _ _ _ qi2 h)
                  have q10 := @Cost.weaken _ _ _ (Pin α → Bool) _ instBusForall _ (fun s => s) (@Cost.own (Bits n) instBusForall) (fun s q => s (Fin.castLE h (DFunLike.coe (Finite.equivFin (Pin α)) q)))
                  have q11 := @Cost.weaken _ _ _ (Option α) _ instBusOption _ _ q10 (fun s => decode? α ((fun s q => s (Fin.castLE h (DFunLike.coe (Finite.equivFin (Pin α)) q))) s))
                  have q12 := @Cost.pull_zero _ ({ s : Bits n // Option.isSome ((fun (s : Bits n) => decode? α ((fun (s : Bits n) (q : Pin α) => s (Fin.castLE h (DFunLike.coe (Finite.equivFin
                                                     (Pin α)) q))) s)) s) = true }) _ _ _ _ q11 Subtype.val
                  have q14 := @instFinitePinForall _ _ _ (@Finite.of_fintype (Fin n) (Fin.fintype n)) (fun (q13 : Fin n) => instFinitePinBool)
                  have q15 := @Cost.const ({ s : Bits n // Option.isSome ((fun (s : Bits n) => decode? α ((fun (s : Bits n) (q : Pin α) => s (Fin.castLE h (DFunLike.coe (Finite.equivFin (Pin α)) q))) s)) s) = true })
                    (Option α) instBusOption (Deck.pull (Deck.add (Deck.add (Deck.own (Bits n)) fun s q => s (Fin.castLE h (DFunLike.coe (Finite.equivFin (Pin α)) q))) fun s => decode? α ((fun s q => s (Fin.castLE h (DFunLike.coe
                    (Finite.equivFin (Pin α)) q))) s)) Subtype.val) none
                  have q16 := @Cost.itePin _ _ _ _ _ _ _ _ _ _ _ (@instFinitePinOption _ _ qi2) (Cost.map (Cost.pair q9 q12) (@eq_pin _ _ q14)) q8 q15
                  have q17 := @Cost.ditePin _ _ _ _ (0 + 0 + 0 + 2 * width (Bits n) + (0 + 0) + 4 * width (Option α)) 0 _ _ _ (@instFinitePinOption _ _ qi2) (fun (s : Bits n) (hz : Option.isSome ((fun (s : Bits n) => decode? α ((fun
                    (s : Bits n) (q : Pin α) => s (Fin.castLE h (DFunLike.coe (Finite.equivFin (Pin α)) q))) s)) s) = true) => if enc h (Option.get ((fun (s : Bits n) => decode? α ((fun (s : Bits n) (q : Pin α) => s (Fin.castLE h
                    (DFunLike.coe (Finite.equivFin (Pin α)) q))) s)) s) hz) = s then (fun (s : Bits n) => decode? α ((fun (s : Bits n) (q : Pin α) => s (Fin.castLE h (DFunLike.coe (Finite.equivFin (Pin α)) q))) s)) s else none) (fun s hz =>
                    none) (@Cost.map _ _ _ Bool Prop _ _ _ _ _ (@Cost.map _ _ _ _ Bool _ _ _ _ _ (@Cost.last _ _ _ _ _) (@isSome α _)) true_eq) q16 (@Cost.const _ _ _ _ _)
                  have q18 := Cost.bind (@Cost.map _ _ _ _ _ _ _ _ _ _ (@Cost.last _ _ _ _ _) (@decode α _ qi3 qi2)) q17
                  exact Cost.le (Cost.bind (@Cost.lam _ _ _ qi2 _ _ _ _ q3) q18) q0)); 
                    (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 qi2 _
                     let q2 := 2 ^ 24 * (1 + n)
                     let q3 := 1 + width α
                     let q4 := 0 + 2048 * q3
                     let q5 := width (Fin n → Bool)
                     let q6 := 0 + 0 + 0 + 2 * q5
                     let q7 := q6 + (0 + 0)
                     let q8 := 4 * width (Option α)
                     let q9 := q7 + q8
                     let q10 := q9 + 0
                     let q11 := 0 + 0 + 0 + q10
                     let q12 := q11 + q8
                     let q13 := q4 + q12
                     let q14 := (tally fun (i : Pin α) => OfNat.ofNat (nat_lit 0)) + q13
                     have q20 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 11)
                     have q21 := Oom.fuse_cancel _ _ _ _ _ _ q20 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q22 := Oom.fuse_both _ _ _ _ _ _ q21 Oom.dotU (Int.ofNat 0) (Int.negSucc 10) (Int.negSucc 0) rfl
                     have q25 := fun (q15 : Oom.Miss true (Oom.dot (Int.negSucc 10) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q16 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0)
                       (Oom.L 1) Oom.dotZ)) → False) => have q18 := (fun (q17 : Oom.Miss true (Oom.dot (Int.negSucc 10) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => q15 q17 :); have q24 := (fun (q19 : Oom.Holds true (Oom.dot
                       (Int.negSucc 10) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q23 := (Oom.fuse_pos _ _ _ _ _ _ q22 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q19 :); (q16 q23 :) :);
                       (Oom.pivot _ _ q18 q24 :)
                     let q27 := Oom.L (width α)
                     let q28 := Oom.dot (Int.ofNat 1) q27 Oom.dotZ
                     let q29 := Oom.dot (Int.negSucc 10) Oom.dotU q28
                     have q34 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 12)
                     have q35 := Oom.fuse_cancel _ _ _ _ _ _ q34 q27 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q36 := Oom.fuse_both _ _ _ _ _ _ q35 Oom.dotU (Int.negSucc 0) (Int.negSucc 10) (Int.negSucc 0) rfl
                     have q38 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                     have q39 := Oom.fuse_left _ _ _ _ _ _ q38 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q40 := Oom.fuse_cancel _ _ _ _ _ _ q39 q27 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q41 := Oom.fuse_both _ _ _ _ _ _ q40 Oom.dotU (Int.negSucc 10) (Int.negSucc 10) (Int.negSucc 21) rfl
                     have q46 := fun (q26 : Oom.Miss true q29 → Oom.Miss true (Oom.dot (Int.negSucc 10) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q30 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                       (Int.negSucc 0) q27 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 10) Oom.dotU (Oom.dot (Int.negSucc 0) q27 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q31 : Oom.Miss true (Oom.dot
                       (Int.negSucc 10) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q42 := (Oom.weaken true true (Int.negSucc 21) (Int.negSucc 10) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q31 :); have q44 := (fun
                       (q33 : Oom.Holds true q29) => have q37 := (Oom.fuse_pos _ _ _ _ _ _ q36 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q33 :); have q43 := (Oom.fuse_pos _ _ _ _ _ _ q41 rfl rfl rfl true _ q42 q33 :);
                       (q30 q37 q43 :) :); (Oom.pivot _ _ (fun (q32 : Oom.Miss true q29) => q26 q32 q31) q44 :)
                     let q48 := Oom.dot (Int.ofNat 1) (Oom.L n) Oom.dotZ
                     let q49 := Oom.dot (Int.negSucc 19) Oom.dotU q48
                     let q51 := Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ
                     let q52 := Oom.dot (Int.negSucc 0) Oom.dotU q51
                     let q53 := Oom.dot (Int.negSucc 0) (Oom.L n) q28
                     let q54 := Oom.dot (Int.negSucc 0) (Oom.L n) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
                     have q59 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 21)
                     have q60 := Oom.fuse_cancel _ _ _ _ _ _ q59 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.negSucc 0) (Int.negSucc 19) (Int.negSucc 0) rfl
                     have q63 := Oom.fuse_left _ _ _ _ _ _ q38 q27 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q64 := Oom.fuse_cancel _ _ _ _ _ _ q63 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.negSucc 10) (Int.negSucc 19) (Int.negSucc 30) rfl
                     have q68 := Oom.fuse_cancel _ _ _ _ _ _ q39 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q69 := Oom.fuse_both _ _ _ _ _ _ q68 Oom.dotU (Int.negSucc 10) (Int.negSucc 19) (Int.negSucc 30) rfl
                     have q74 := fun (q47 : Oom.Miss true q49 → Oom.Miss true q29 → Oom.Miss true (Oom.dot (Int.negSucc 10) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q50 : Oom.Miss false q52 → Oom.Miss true (Oom.dot
                       (Int.negSucc 10) Oom.dotU q53) → Oom.Miss true (Oom.dot (Int.negSucc 10) Oom.dotU q54) → False) (q55 : Oom.Miss true q29) (q56 : Oom.Miss true (Oom.dot (Int.negSucc 10) Oom.dotU (Oom.dot (Int.ofNat 1)
                       (Oom.L 1) Oom.dotZ))) => have q66 := (Oom.weaken true true (Int.negSucc 30) (Int.negSucc 10) q28 rfl q55 :); have q70 := (Oom.weaken true true (Int.negSucc 30) (Int.negSucc 10) (Oom.dot (Int.ofNat 1)
                       (Oom.L 1) Oom.dotZ) rfl q56 :); have q72 := (fun (q58 : Oom.Holds true q49) => have q62 := (Oom.fuse_pos _ _ _ _ _ _ q61 rfl rfl rfl false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q58 :);
                       have q67 := (Oom.fuse_pos _ _ _ _ _ _ q65 rfl rfl rfl true _ q66 q58 :); have q71 := (Oom.fuse_pos _ _ _ _ _ _ q69 rfl rfl rfl true _ q70 q58 :); (q50 q62 q67 q71 :) :);
                       (Oom.pivot _ _ (fun (q57 : Oom.Miss true q49) => q47 q57 q55 q56) q72 :)
                     let q77 := Oom.dot (Int.negSucc 17) Oom.dotU q28
                     have q88 := fun (q75 : Oom.Miss false (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2048) Oom.dotZ)) → False) (q76 : Oom.Miss true q49 → Oom.Miss true q77 → Oom.Miss true (Oom.dot
                       (Int.negSucc 17) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.negSucc 21) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 2048) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss true
                       (Oom.dot (Int.negSucc 21) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 2048) q28)) → False) (q78 : Oom.Miss true q49) (q79 : Oom.Miss true q29) (q80 : Oom.Miss true (Oom.dot (Int.negSucc 10) Oom.dotU (Oom.dot (Int.ofNat 1)
                       (Oom.L 1) Oom.dotZ))) => have q82 := (fun (q81 : Oom.Miss false (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2048) Oom.dotZ))) => q75 q81 :); have q84 := (Oom.weaken true true (Int.negSucc 17)
                       (Int.negSucc 10) q28 rfl q79 :); have q85 := (Oom.weaken true true (Int.negSucc 17) (Int.negSucc 10) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ) rfl q80 :); have q87 := (fun (q83 : Oom.Holds false (Oom.dot
                       (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2048) Oom.dotZ))) => q76 q78 q84 q85 (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _
                       (@Oom.fuse_cancel _ _ _ _ _ _ q39 _ _ _ rfl) _ _ _ _ rfl) rfl rfl rfl _ _ q80 q83) (@Oom.fuse_pos _ _ _ _ _ q29 (@Oom.fuse_both _ _ _ _ _ q28
                       (@Oom.fuse_cancel _ _ _ q28 _ q28 q63 _ _ _ rfl) _ _ _ _ rfl) rfl rfl rfl _ _ q79 q83) :); (Oom.pivot _ _ q82 q87 :)
                     have q89 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 2048) 11 (@Eq.refl Bool true)
                     let q91 := Oom.L q3
                     let q92 := Oom.dot (Int.ofNat 1) q91 (Oom.dot (Int.ofNat 1) (Oom.L 2048) Oom.dotZ)
                     let q93 := Oom.dot (Int.negSucc 22) Oom.dotU q92
                     have q103 := Oom.fuse_right _ _ _ _ _ _ q39 (Oom.L 2048) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 q91 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q105 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 1) (Int.negSucc 22) (Int.negSucc 21) (@Eq.refl ℤ (Int.negSucc 21))
                     have q107 := Oom.fuse_right _ _ _ _ _ _ q63 (Oom.L 2048) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q108 := Oom.fuse_cancel _ _ _ _ _ _ q107 q91 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q109 := Oom.fuse_both _ _ _ _ _ _ q108 Oom.dotU (Int.ofNat 1) (Int.negSucc 22) (Int.negSucc 21) (@Eq.refl ℤ (Int.negSucc 21))
                     have q112 := fun (q90 : Oom.Miss true q49 → Oom.Miss true q77 → Oom.Miss true (Oom.dot (Int.negSucc 17) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → Oom.Miss true q93 → False) (q94 : Oom.Miss false (Oom.dot
                       (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q91 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q91 q28)) → False) (q95 : Oom.Miss true q49)
                       (q96 : Oom.Miss true q77) (q97 : Oom.Miss true (Oom.dot (Int.negSucc 17) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q98 : Oom.Miss true (Oom.dot (Int.negSucc 21) Oom.dotU (Oom.dot (Int.ofNat 1)
                       (Oom.L 2048) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) (q99 : Oom.Miss true (Oom.dot (Int.negSucc 21) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 2048) q28))) => have q101 := (fun (q100 : Oom.Miss true q93) =>
                       q90 q95 q96 q97 q100 :); have q111 := (fun (q102 : Oom.Holds true q93) => have q106 := (Oom.fuse_pos _ _ _ _ _ _ q105 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q98 q102 :);
                       have q110 := (Oom.fuse_pos _ _ _ _ _ _ q109 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q99 q102 :); (q94 q106 q110 :) :); (Oom.pivot _ _ q101 q111 :)
                     let q114 := Oom.L (2048 * q3)
                     let q115 := Oom.dot (Int.ofNat 1) q114 Oom.dotZ
                     let q116 := Oom.dot (Int.negSucc 22) Oom.dotU q115
                     have q125 := Oom.fuse_left _ _ _ _ _ _ q38 (Oom.L 2048) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q126 := Oom.fuse_left _ _ _ _ _ _ q125 q91 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q127 := Oom.fuse_cancel _ _ _ _ _ _ q126 q114 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q128 := Oom.fuse_both _ _ _ _ _ _ q127 Oom.dotU (Int.ofNat 0) (Int.negSucc 22) (Int.negSucc 22) rfl
                     have q130 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 24)
                     have q131 := Oom.fuse_cancel _ _ _ _ _ _ q130 q114 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q132 := Oom.fuse_both _ _ _ _ _ _ q131 Oom.dotU (Int.negSucc 0) (Int.negSucc 22) (Int.negSucc 0) rfl
                     have q135 := fun (q113 : Oom.Miss true q116 → Oom.Miss true q49 → Oom.Miss true q77 → Oom.Miss true (Oom.dot (Int.negSucc 17) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)) → False) (q117 : Oom.Miss false (Oom.dot
                       (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q114 q92)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q114 Oom.dotZ)) → False) (q118 : Oom.Miss true q49) (q119 : Oom.Miss true q77)
                       (q120 : Oom.Miss true (Oom.dot (Int.negSucc 17) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) (q121 : Oom.Miss true q93) => have q123 := (fun (q122 : Oom.Miss true q116) => q113 q122 q118 q119 q120 :);
                       have q134 := (fun (q124 : Oom.Holds true q116) => have q129 := (Oom.fuse_pos _ _ _ _ _ _ q128 rfl rfl rfl false _ q121 q124 :); have q133 := (Oom.fuse_pos _ _ _ _ _ _ q132 (@Eq.refl Bool true) (@Eq.refl Bool true)
                       (@Eq.refl Bool true) false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q124 :); (q117 q129 q133 :) :); (Oom.pivot _ _ q123 q134 :)
                     let q137 := Oom.L q4
                     let q138 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q137 q115)
                     let q140 := Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.ofNat 1) q137 Oom.dotZ)
                     have q147 := Oom.fuse_right _ _ _ _ _ _ q38 q114 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q148 := Oom.fuse_cancel _ _ _ _ _ _ q147 q137 (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q149 := Oom.fuse_both _ _ _ _ _ _ q148 Oom.dotU (Int.negSucc 22) (Int.ofNat 0) (Int.negSucc 22) rfl
                     have q153 := fun (q136 : Oom.Miss false q138 → False) (q139 : Oom.Miss true q140 → Oom.Miss true q49 → Oom.Miss true q77 → Oom.Miss true (Oom.dot (Int.negSucc 17) Oom.dotU (Oom.dot (Int.ofNat 1)
                       (Oom.L 1) Oom.dotZ)) → False) (q141 : Oom.Miss true q116) (q142 : Oom.Miss true q49) (q143 : Oom.Miss true q77) (q144 : Oom.Miss true (Oom.dot (Int.negSucc 17) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) =>
                       have q151 := (fun (q146 : Oom.Holds false q138) => have q150 := (Oom.fuse_pos _ _ _ _ _ _ q149 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q141 q146 :); (q139 q150 q142 q143 q144 :) :);
                       (Oom.pivot _ _ (fun (q145 : Oom.Miss false q138) => q136 q145) q151 :)
                     have q154 := And.right (And.right (@Oom.Laws.L_add_up _ _ q4 rfl))
                     have q155 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q157 := Oom.fuse_pos _ _ _ _ _ _ q156 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                     have q158 := Oom.FM.Forward.constImp (Oom.Miss false q138) _ q157
                     have q159 := Oom.FM.Forward.lift2 (Oom.Miss false q138) _ _ q154 (@Oom.FM.Forward.trivialImp _) q158
                     let q161 := Oom.L q7
                     let q162 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q161 q48)
                     let q164 := Oom.dot (Int.negSucc 20) Oom.dotU (Oom.dot (Int.ofNat 1) q161 Oom.dotZ)
                     have q171 := Oom.fuse_right _ _ _ _ _ _ q38 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q172 := Oom.fuse_cancel _ _ _ _ _ _ q171 q161 (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.negSucc 20) (Int.ofNat 1) (Int.negSucc 19) rfl
                     have q177 := fun (q160 : Oom.Miss false q162 → False) (q163 : Oom.Miss true q140 → Oom.Miss true q164 → Oom.Miss true q77 → Oom.Miss true (Oom.dot (Int.negSucc 17) Oom.dotU (Oom.dot (Int.ofNat 1)
                       (Oom.L 1) Oom.dotZ)) → False) (q165 : Oom.Miss true q140) (q166 : Oom.Miss true q49) (q167 : Oom.Miss true q77) (q168 : Oom.Miss true (Oom.dot (Int.negSucc 17) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) =>
                       have q175 := (fun (q170 : Oom.Holds false q162) => have q174 := (Oom.fuse_pos _ _ _ _ _ _ q173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q166 q170 :); (q163 q165 q174 q167 q168 :) :);
                       (Oom.pivot _ _ (fun (q169 : Oom.Miss false q162) => q160 q169) q175 :)
                     have q178 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q7))
                     have q179 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                     have q180 := Oom.fuse_right _ _ _ _ _ _ q179 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                     let q181 := Oom.L q6
                     have q182 := Oom.fuse_left _ _ _ _ _ _ q180 q181 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q183 := Oom.fuse_cancel _ _ _ _ _ _ q182 q161 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                     have q184 := Oom.fuse_both _ _ _ _ _ _ q183 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q185 := And.right (And.right (@Oom.Laws.L_add_up _ _ q6 rfl))
                     let q187 := Oom.L (2 * q5)
                     have q190 := fun (q186 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q187 (Oom.dot (Int.ofNat 1) (Oom.L q5) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ))))) (q188 : Oom.Miss false (Oom.dot
                       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q187 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (2 * q5))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q187 _ _ _
                       (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q186) q188
                     have q191 := Oom.fuse_left _ _ _ _ _ _ q180 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q192 := Oom.fuse_left _ _ _ _ _ _ q191 (Oom.L q5) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q193 := Oom.fuse_cancel _ _ _ _ _ _ q192 q187 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                     have q194 := Oom.fuse_both _ _ _ _ _ _ q193 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                     have q195 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q196 := Oom.fuse_left _ _ _ _ _ _ q195 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q197 := Oom.fuse_cancel _ _ _ _ _ _ q196 (Oom.L q5) (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q198 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                     have q200 := @width_pi _ _ _ (@Finite.of_fintype (Fin n) (Fin.fintype n)) (fun (q199 : Fin n) => instFinitePinBool)
                     have q201 := @Finite.of_fintype (Fin n) (Fin.fintype n)
                     have q202 := @Eq.refl ℕ (@Finset.sum (Fin n) ℕ _ (@univ (Fin n) (Fintype.ofFinite (Fin n))) (fun i => width Bool))
                     have q203 := Oom.eq_le (tally fun (i : Fin n) => width Bool) _ q202
                     let q205 := Oom.L (Nat.card (Fin n) * peak fun (i : Fin n) => width Bool)
                     have q208 := fun (q204 : Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q205 (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (peak fun (i : Fin n) => width Bool)) (Oom.dot (Int.ofNat
                       (nat_lit 1)) (Oom.L (Nat.card (Fin n))) Oom.dotZ))))) (q206 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q205 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl)
                       (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q205 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q204) q206
                     have q209 := Oom.fuse_left _ _ _ _ _ _ q180 (Oom.L (Nat.card (Fin n))) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q210 := Oom.fuse_left _ _ _ _ _ _ q209 (Oom.L (peak fun (i : Fin n) => width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 q205 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                     have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                     have q213 := Oom.fuse_left _ _ _ _ _ _ q38 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q214 := Oom.fuse_left _ _ _ _ _ _ q213 (Oom.L (Nat.card (Fin n))) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q215 := Oom.fuse_cancel _ _ _ _ _ _ q214 (Oom.L (peak fun (i : Fin n) => width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q216 := Oom.fuse_both _ _ _ _ _ _ q215 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                     have q217 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_fin n))
                     have q218 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card (Fin n))) q48)) q217
                     have q219 := Oom.fuse_cancel _ _ _ _ _ _ q195 (Oom.L (Nat.card (Fin n))) (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q220 := Oom.fuse_both _ _ _ _ _ _ q219 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                     have q221 := Oom.fuse_pos _ _ _ _ _ _ q220 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q218
                     have q223 := peak_le (fun (q222 : Fin n) => Nat.le_refl (width Bool))
                     have q224 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L (width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                     have q226 := Oom.fuse_left _ _ _ _ _ _ q179 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q227 := Oom.fuse_cancel _ _ _ _ _ _ q226 (Oom.L (width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q228 := Oom.fuse_both _ _ _ _ _ _ q227 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                     have q229 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q230 := Oom.fuse_both _ _ _ _ _ _ q229 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                     have q231 := Oom.fuse_pos _ _ _ _ _ _ q230 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
                     have q232 := Oom.fuse_neg _ _ _ _ _ _ q228 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q231
                     have q233 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                       (Oom.eq_le _ _ width_bool)) q232
                     have q234 := Oom.fuse_pos _ _ _ _ _ _ q225 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q233)
                     have q235 := Oom.fuse_left _ _ _ _ _ _ q179 (Oom.L (width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q236 := Oom.fuse_cancel _ _ _ _ _ _ q235 (Oom.L (peak fun (i : Fin n) => width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q237 := Oom.fuse_both _ _ _ _ _ _ q236 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                     have q238 := Oom.fuse_neg _ _ _ _ _ _ q237 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q234
                     have q239 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : Fin n) => width Bool)) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L
                       (width Bool)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q223) q238
                     have q240 := Oom.fuse_pos _ _ _ _ _ _ q216 rfl rfl rfl true _ q221 (Oom.FM.Forward.toHolds _ _ q239)
                     have q241 := Oom.fuse_neg _ _ _ _ _ _ q212 rfl rfl rfl false false q240
                     let q243 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L n) (Oom.dot (Int.negSucc 0) q27 Oom.dotZ))
                     have q245 := fun (q242 : Oom.Miss false q243) => Oom.Laws.L_leRow _ _ h (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q27 _ _ _ rfl) q242)
                     have q246 := Oom.fuse_right _ _ _ _ _ _ q38 q27 (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q247 := Oom.fuse_cancel _ _ _ _ _ _ q246 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                     have q249 := Oom.fuse_cancel _ _ _ _ _ _ q38 q27 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q250 := Oom.fuse_both _ _ _ _ _ _ q249 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                     have q251 := Oom.fuse_pos _ _ _ _ _ _ q250 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
                     have q252 := Oom.fuse_pos _ _ _ _ _ _ q248 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q251 (Oom.FM.Forward.toHolds _ _ q245)
                     have q253 := Oom.fuse_cancel _ _ _ _ _ _ q180 q205 (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q254 := Oom.fuse_both _ _ _ _ _ _ q253 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                     have q255 := Oom.fuse_neg _ _ _ _ _ _ q254 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q252
                     have q256 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q208 q241 q255)
                     have q257 := Oom.fuse_cancel _ _ _ _ _ _ q195 q205 (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q258 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                     have q259 := Oom.fuse_pos _ _ _ _ _ _ q258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q256
                     have q260 := Oom.fuse_left _ _ _ _ _ _ q180 q205 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q261 := Oom.fuse_cancel _ _ _ _ _ _ q260 (@Oom.L (@Finset.sum (Fin n) ℕ _ (@univ (Fin n) (Fintype.ofFinite (Fin n))) (fun i => width Bool))) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                     have q263 := Oom.fuse_neg _ _ _ _ _ _ q262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q259
                     have q264 := @Oom.sum_bound (Fin n) (Fintype.ofFinite (Fin n)) (fun i => width Bool)
                     have q265 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Fin n) ℕ _ (@univ (Fin n) (Fintype.ofFinite (Fin n))) (fun i => width Bool))) (Oom.dot
                       (Int.ofNat 1) q205 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q264) q263
                     have q266 := Oom.fuse_cancel _ _ _ _ _ _ q195 (@Oom.L (@Finset.sum (Fin n) ℕ _ (@univ (Fin n) (Fintype.ofFinite (Fin n))) (fun i => width Bool))) (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q267 := Oom.fuse_both _ _ _ _ _ _ q266 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                     have q268 := Oom.fuse_pos _ _ _ _ _ _ q267 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q265)
                     have q269 := Oom.fuse_left _ _ _ _ _ _ q180 (@Oom.L (@Finset.sum (Fin n) ℕ _ (@univ (Fin n) (Fintype.ofFinite (Fin n))) (fun i => width Bool))) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q270 := Oom.fuse_cancel _ _ _ _ _ _ q269 (Oom.L (tally fun (i : Fin n) => width Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q271 := Oom.fuse_both _ _ _ _ _ _ q270 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                     have q272 := Oom.fuse_neg _ _ _ _ _ _ q271 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q268
                     have q273 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L (tally fun (i : Fin n) => width Bool)) (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum (Fin n) ℕ _ (@univ
                       (Fin n) (Fintype.ofFinite (Fin n))) (fun i => width Bool))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q203) q272
                     have q274 := Oom.fuse_cancel _ _ _ _ _ _ q195 (Oom.L (tally fun (i : Fin n) => width Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q275 := Oom.fuse_both _ _ _ _ _ _ q274 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                     have q276 := Oom.fuse_pos _ _ _ _ _ _ q275 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q273)
                     have q277 := Oom.fuse_left _ _ _ _ _ _ q180 (Oom.L (tally fun (i : Fin n) => width Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q278 := Oom.fuse_cancel _ _ _ _ _ _ q277 (Oom.L q5) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q279 := Oom.fuse_both _ _ _ _ _ _ q278 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                     have q280 := Oom.fuse_neg _ _ _ _ _ _ q279 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q276
                     have q281 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L q5) (Oom.dot (Int.ofNat (nat_lit 1)) (Oom.L (tally fun (i : Fin n) =>
                       width Bool)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q200)) q280
                     have q282 := Oom.fuse_pos _ _ _ _ _ _ q198 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q38 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                       (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))) (Oom.FM.Forward.toHolds _ _ q281)
                     have q283 := Oom.fuse_neg _ _ _ _ _ _ q194 rfl rfl rfl false false q282
                     have q284 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) rfl
                     have q285 := Oom.fuse_both _ _ _ _ _ _ q249 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q286 := Oom.fuse_pos _ _ _ _ _ _ q285 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base _))
                     have q287 := Oom.fuse_pos _ _ _ _ _ _ q284 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q286 (Oom.FM.Forward.toHolds _ _ q245)
                     have q288 := Oom.fuse_cancel _ _ _ _ _ _ q180 q187 (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q289 := Oom.fuse_both _ _ _ _ _ _ q288 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
                     have q290 := Oom.fuse_neg _ _ _ _ _ _ q289 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q287
                     have q291 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q190 q283 q290)
                     have q292 := Oom.fuse_cancel _ _ _ _ _ _ q195 q187 (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q293 := Oom.fuse_both _ _ _ _ _ _ q292 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                     have q294 := Oom.fuse_pos _ _ _ _ _ _ q293 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q291
                     have q295 := Oom.fuse_left _ _ _ _ _ _ q180 q187 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q296 := Oom.fuse_cancel _ _ _ _ _ _ q295 q181 (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q297 := Oom.fuse_both _ _ _ _ _ _ q296 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                     have q298 := Oom.fuse_neg _ _ _ _ _ _ q297 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q294
                     have q299 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0 + 0)))
                     have q300 := Oom.fuse_left _ _ _ _ _ _ q179 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q301 := Oom.fuse_cancel _ _ _ _ _ _ q300 (Oom.L (0 + 0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q302 := Oom.fuse_both _ _ _ _ _ _ q301 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                     have q303 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                     have q304 := Oom.fuse_pos _ _ _ _ _ _ q303 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_zeroRow _ rfl))
                     have q305 := Oom.fuse_neg _ _ _ _ _ _ q302 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q304
                     have q306 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (0 + 0)))
                     have q307 := Oom.fuse_cancel _ _ _ _ _ _ q300 (Oom.L (0 + 0)) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q308 := Oom.fuse_both _ _ _ _ _ _ q307 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q309 := Oom.fuse_neg _ _ _ _ _ _ q308 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q304
                     have q310 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) Oom.dotZ))) _ q157
                     have q311 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q306) q309 q310
                     have q312 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L (0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q313 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q314 := Oom.fuse_pos _ _ _ _ _ _ q313 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q311)
                     have q315 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) Oom.dotZ))) _ q314
                     have q316 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (0 + 0 + 0)) (Oom.dot (Int.ofNat 1) (Oom.L 0) Oom.dotZ)))) _ _ (And.right q299) q305 q315
                     have q317 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L (0 + 0 + 0)) (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q318 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                     have q319 := Oom.fuse_pos _ _ _ _ _ _ q318 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q316)
                     have q320 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q181 q48))) _ q319
                     have q321 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q181 (Oom.dot (Int.ofNat 1) q187 Oom.dotZ)))) _ _ q185 q298 q320
                     have q322 := Oom.fuse_cancel _ _ _ _ _ _ q195 q181 (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q323 := Oom.fuse_both _ _ _ _ _ _ q322 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                     have q324 := Oom.fuse_pos _ _ _ _ _ _ q323 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q321)
                     have q325 := Oom.fuse_neg _ _ _ _ _ _ q184 rfl rfl rfl false false q324
                     have q326 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q161 (Oom.dot (Int.ofNat 1) q181 Oom.dotZ)))) _ _ (And.left q178) q325 (@Oom.FM.Forward.constImp _ _ q314)
                     have q338 := fun (q327 : Oom.Miss false (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ)) → False) (q328 : Oom.Miss true q140 → Oom.Miss true q164 → Oom.Miss true (Oom.dot
                       (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) q28)) → Oom.Miss true (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False)
                       (q329 : Oom.Miss true q140) (q330 : Oom.Miss true q164) (q331 : Oom.Miss true q77) (q332 : Oom.Miss true (Oom.dot (Int.negSucc 17) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) => have q334 := (fun
                       (q333 : Oom.Miss false (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ))) => q327 q333 :); have q337 := (fun (q335 : Oom.Holds false (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0)
                       (Oom.L 4) Oom.dotZ))) => q328 q329 q330 (@Oom.fuse_pos _ _ _ _ _ q77 (@Oom.fuse_both _ _ _ _ _ q28 (@Oom.fuse_cancel _ _ _ q28 _ q28 q63 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true)
                       (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q331 q335) (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q39 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true)
                       (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q332 q335) :); (Oom.pivot _ _ q334 q337 :)
                     have q339 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 4) 2 (@Eq.refl Bool true)
                     let q341 := Oom.L (width α + 1)
                     let q342 := Oom.dot (Int.negSucc 20) Oom.dotU (Oom.dot (Int.ofNat 1) q341 (Oom.dot (Int.ofNat 1) (Oom.L 4) Oom.dotZ))
                     have q351 := Oom.fuse_right _ _ _ _ _ _ q63 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q352 := Oom.fuse_cancel _ _ _ _ _ _ q351 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q353 := Oom.fuse_both _ _ _ _ _ _ q352 Oom.dotU (Int.ofNat 1) (Int.negSucc 20) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
                     have q355 := Oom.fuse_right _ _ _ _ _ _ q39 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q356 := Oom.fuse_cancel _ _ _ _ _ _ q355 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q357 := Oom.fuse_both _ _ _ _ _ _ q356 Oom.dotU (Int.ofNat 1) (Int.negSucc 20) (Int.negSucc 19) (@Eq.refl ℤ (Int.negSucc 19))
                     have q360 := fun (q340 : Oom.Miss true q140 → Oom.Miss true q164 → Oom.Miss true q342 → False) (q343 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q341 q28)) → Oom.Miss false (Oom.dot
                       (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q341 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q344 : Oom.Miss true q140) (q345 : Oom.Miss true q164) (q346 : Oom.Miss true (Oom.dot
                       (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) q28))) (q347 : Oom.Miss true (Oom.dot (Int.negSucc 19) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) =>
                       have q349 := (fun (q348 : Oom.Miss true q342) => q340 q344 q345 q348 :); have q359 := (fun (q350 : Oom.Holds true q342) => have q354 := (Oom.fuse_pos _ _ _ _ _ _ q353 (@Eq.refl Bool true) (@Eq.refl Bool true)
                       (@Eq.refl Bool true) false _ q346 q350 :); have q358 := (Oom.fuse_pos _ _ _ _ _ _ q357 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q347 q350 :); (q343 q354 q358 :) :);
                       (Oom.pivot _ _ q349 q359 :)
                     let q362 := Oom.L (width (Option α))
                     let q363 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q362 (Oom.dot (Int.ofNat 1) q341 Oom.dotZ))
                     let q365 := Oom.dot (Int.ofNat 1) q362 (Oom.dot (Int.ofNat 1) (Oom.L 4) Oom.dotZ)
                     have q371 := Oom.fuse_left _ _ _ _ _ _ q38 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q372 := Oom.fuse_right _ _ _ _ _ _ q371 q341 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q373 := Oom.fuse_cancel _ _ _ _ _ _ q372 q362 (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q374 := Oom.fuse_both _ _ _ _ _ _ q373 Oom.dotU (Int.negSucc 20) (Int.ofNat 0) (Int.negSucc 20) (@Eq.refl ℤ (Int.negSucc 20))
                     have q378 := fun (q361 : Oom.Miss false q363 → False) (q364 : Oom.Miss true q140 → Oom.Miss true q164 → Oom.Miss true (Oom.dot (Int.negSucc 20) Oom.dotU q365) → False) (q366 : Oom.Miss true q140)
                       (q367 : Oom.Miss true q164) (q368 : Oom.Miss true q342) => have q376 := (fun (q370 : Oom.Holds false q363) => have q375 := (Oom.fuse_pos _ _ _ _ _ _ q374 rfl rfl rfl true _ q368 q370 :); (q364 q366 q367 q375 :) :);
                       (Oom.pivot _ _ (fun (q369 : Oom.Miss false q363) => q361 q369) q376 :)
                     have q379 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_option _ _ qi2))
                     let q381 := Oom.L q8
                     let q382 := Oom.dot (Int.ofNat 1) q381 Oom.dotZ
                     let q383 := Oom.dot (Int.negSucc 20) Oom.dotU q382
                     have q391 := Oom.fuse_left _ _ _ _ _ _ q371 q362 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q392 := Oom.fuse_cancel _ _ _ _ _ _ q391 q381 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q393 := Oom.fuse_both _ _ _ _ _ _ q392 Oom.dotU (Int.ofNat 0) (Int.negSucc 20) (Int.negSucc 20) rfl
                     have q395 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 22)
                     have q396 := Oom.fuse_cancel _ _ _ _ _ _ q395 q381 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q397 := Oom.fuse_both _ _ _ _ _ _ q396 Oom.dotU (Int.negSucc 0) (Int.negSucc 20) (Int.negSucc 0) rfl
                     have q400 := fun (q380 : Oom.Miss true q140 → Oom.Miss true q383 → Oom.Miss true q164 → False) (q384 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q381 q365)) → Oom.Miss false (Oom.dot
                       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q381 Oom.dotZ)) → False) (q385 : Oom.Miss true q140) (q386 : Oom.Miss true q164) (q387 : Oom.Miss true (Oom.dot (Int.negSucc 20) Oom.dotU q365)) => have q389 := (fun
                       (q388 : Oom.Miss true q383) => q380 q385 q388 q386 :); have q399 := (fun (q390 : Oom.Holds true q383) => have q394 := (Oom.fuse_pos _ _ _ _ _ _ q393 (@Eq.refl Bool true) (@Eq.refl Bool true)
                       (@Eq.refl Bool true) false _ q387 q390 :); have q398 := (Oom.fuse_pos _ _ _ _ _ _ q397 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg true (Int.negSucc 0) rfl) q390 :);
                       (q384 q394 q398 :) :); (Oom.pivot _ _ q389 q399 :)
                     let q402 := Oom.L q9
                     let q403 := Oom.dot (Int.ofNat 1) q402 Oom.dotZ
                     let q404 := Oom.dot (Int.negSucc 21) Oom.dotU q403
                     let q405 := Oom.dot (Int.negSucc 21) Oom.dotU q382
                     have q414 := Oom.fuse_left _ _ _ _ _ _ q38 q161 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q415 := Oom.fuse_cancel _ _ _ _ _ _ q414 q402 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q416 := Oom.fuse_both _ _ _ _ _ _ q415 Oom.dotU (Int.ofNat 1) (Int.negSucc 21) (Int.negSucc 20) (@Eq.refl ℤ (Int.negSucc 20))
                     have q418 := Oom.fuse_left _ _ _ _ _ _ q38 q381 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q419 := Oom.fuse_cancel _ _ _ _ _ _ q418 q402 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.ofNat 1) (Int.negSucc 21) (Int.negSucc 20) rfl
                     have q423 := fun (q401 : Oom.Miss true q140 → Oom.Miss true q404 → Oom.Miss true q405 → False) (q406 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q402 (Oom.dot
                       (Int.ofNat 1) q161 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q402 q382)) → False) (q407 : Oom.Miss true q140) (q408 : Oom.Miss true q383) (q409 : Oom.Miss true q164) =>
                       have q411 := (Oom.weaken true true (Int.negSucc 21) (Int.negSucc 20) q382 rfl q408 :); have q412 := (fun (q410 : Oom.Miss true q404) => q401 q407 q410 q411 :); have q422 := (fun (q413 : Oom.Holds true q404) =>
                       have q417 := (Oom.fuse_pos _ _ _ _ _ _ q416 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q409 q413 :); have q421 := (Oom.fuse_pos _ _ _ _ _ _ q420 (@Eq.refl Bool true) (@Eq.refl Bool true)
                       (@Eq.refl Bool true) false _ q408 q413 :); (q406 q417 q421 :) :); (Oom.pivot _ _ q412 q422 :)
                     let q425 := Oom.L q11
                     let q426 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q425 q403)
                     have q433 := Oom.fuse_right _ _ _ _ _ _ q38 q402 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q434 := Oom.fuse_cancel _ _ _ _ _ _ q433 q425 (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q435 := Oom.fuse_both _ _ _ _ _ _ q434 Oom.dotU (Int.negSucc 21) (Int.ofNat 0) (Int.negSucc 21) rfl
                     have q439 := fun (q424 : Oom.Miss false q426 → False) (q427 : Oom.Miss true q140 → Oom.Miss true (Oom.dot (Int.negSucc 21) Oom.dotU (Oom.dot (Int.ofNat 1) q425 Oom.dotZ)) → Oom.Miss true q405 → False)
                       (q428 : Oom.Miss true q140) (q429 : Oom.Miss true q404) (q430 : Oom.Miss true q405) => have q437 := (fun (q432 : Oom.Holds false q426) => have q436 := (Oom.fuse_pos _ _ _ _ _ _ q435 (@Eq.refl Bool true)
                       (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q429 q432 :); (q427 q428 q436 q430 :) :); (Oom.pivot _ _ (fun (q431 : Oom.Miss false q426) => q424 q431) q437 :)
                     have q440 := And.right (And.right (@Oom.Laws.L_add_up _ q10 q11 rfl))
                     have q441 := Oom.fuse_right _ _ _ _ _ _ q179 q402 (Int.ofNat 1) (Int.negSucc 0) rfl
                     let q442 := Oom.L q10
                     have q443 := Oom.fuse_left _ _ _ _ _ _ q441 q442 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q444 := Oom.fuse_cancel _ _ _ _ _ _ q443 q425 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                     have q445 := Oom.fuse_both _ _ _ _ _ _ q444 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                     have q446 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q10))
                     let q447 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q442 q403)
                     have q448 := Oom.FM.Forward.lift2 (Oom.Miss false q447) _ _ (And.left q446) (@Oom.FM.Forward.trivialImp _) (@Oom.FM.Forward.constImp _ _ q157)
                     have q449 := Oom.fuse_cancel _ _ _ _ _ _ q38 q402 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q450 := Oom.fuse_cancel _ _ _ _ _ _ q449 q442 (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q451 := Oom.fuse_both _ _ _ _ _ _ q450 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                     have q452 := Oom.fuse_pos _ _ _ _ _ _ q451 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q448)
                     have q453 := Oom.fuse_neg _ _ _ _ _ _ q445 rfl rfl rfl false false q452
                     have q454 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q425 (Oom.dot (Int.ofNat 1) q442 Oom.dotZ)))) _ _ q440 q453 (@Oom.FM.Forward.constImp _ _ q319)
                     let q456 := Oom.L q12
                     let q457 := Oom.dot (Int.negSucc 22) Oom.dotU (Oom.dot (Int.ofNat 1) q456 Oom.dotZ)
                     have q465 := Oom.fuse_left _ _ _ _ _ _ q38 q425 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q466 := Oom.fuse_cancel _ _ _ _ _ _ q465 q456 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q467 := Oom.fuse_both _ _ _ _ _ _ q466 Oom.dotU (Int.ofNat 1) (Int.negSucc 22) (Int.negSucc 21) (@Eq.refl ℤ (Int.negSucc 21))
                     have q471 := fun (q455 : Oom.Miss true q140 → Oom.Miss true q457 → False) (q458 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q456 (Oom.dot (Int.ofNat 1) q425 Oom.dotZ))) → Oom.Miss false
                       (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q456 q382)) → False) (q459 : Oom.Miss true q140) (q460 : Oom.Miss true (Oom.dot (Int.negSucc 21) Oom.dotU (Oom.dot (Int.ofNat 1) q425 Oom.dotZ)))
                       (q461 : Oom.Miss true q405) => have q463 := (fun (q462 : Oom.Miss true q457) => q455 q459 q462 :); have q470 := (fun (q464 : Oom.Holds true q457) => have q468 := (Oom.fuse_pos _ _ _ _ _ _ q467 (@Eq.refl Bool true)
                       (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q460 q464 :); (q458 q468 (@Oom.fuse_pos _ _ _ _ q457 q405 (@Oom.fuse_both _ _ _ _ _ q382 (@Oom.fuse_cancel _ _ _ q382 _ q382 q418 q456 _ _ (@Eq.refl ℤ
                       (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.negSucc 21))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q461 q464) :) :); (Oom.pivot _ _ q463 q470 :)
                     let q473 := Oom.L q13
                     let q474 := Oom.dot (Int.ofNat 1) q473 Oom.dotZ
                     let q475 := Oom.dot (Int.negSucc 23) Oom.dotU q474
                     have q481 := Oom.fuse_left _ _ _ _ _ _ q38 q137 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q482 := Oom.fuse_cancel _ _ _ _ _ _ q481 q473 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q483 := Oom.fuse_both _ _ _ _ _ _ q482 Oom.dotU (Int.ofNat 1) (Int.negSucc 23) (Int.negSucc 22) (@Eq.refl ℤ (Int.negSucc 22))
                     have q485 := Oom.fuse_left _ _ _ _ _ _ q38 q456 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q486 := Oom.fuse_cancel _ _ _ _ _ _ q485 q473 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q487 := Oom.fuse_both _ _ _ _ _ _ q486 Oom.dotU (Int.ofNat 1) (Int.negSucc 23) (Int.negSucc 22) (@Eq.refl ℤ (Int.negSucc 22))
                     have q491 := fun (q472 : Oom.Miss true q475 → False) (q476 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q473 (Oom.dot (Int.ofNat 1) q137 Oom.dotZ))) → Oom.Miss false (Oom.dot
                       (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q473 (Oom.dot (Int.ofNat 1) q456 Oom.dotZ))) → False) (q477 : Oom.Miss true q140) (q478 : Oom.Miss true q457) => have q489 := (fun (q480 : Oom.Holds true q475) =>
                       have q484 := (Oom.fuse_pos _ _ _ _ _ _ q483 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q477 q480 :); have q488 := (Oom.fuse_pos _ _ _ _ _ _ q487 (@Eq.refl Bool true) (@Eq.refl Bool true)
                       (@Eq.refl Bool true) false _ q478 q480 :); (q476 q484 q488 :) :); (Oom.pivot _ _ (fun (q479 : Oom.Miss true q475) => q472 q479) q489 :)
                     let q493 := Oom.L q14
                     let q494 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q493 q474)
                     have q499 := Oom.fuse_right _ _ _ _ _ _ q38 q473 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q500 := Oom.fuse_cancel _ _ _ _ _ _ q499 q493 (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q501 := Oom.fuse_both _ _ _ _ _ _ q500 Oom.dotU (Int.negSucc 23) (Int.ofNat 0) (Int.negSucc 23) rfl
                     have q505 := fun (q492 : Oom.Miss false q494 → False) (q495 : Oom.Miss true (Oom.dot (Int.negSucc 23) Oom.dotU (Oom.dot (Int.ofNat 1) q493 Oom.dotZ)) → False) (q496 : Oom.Miss true q475) => have q503 := (fun
                       (q498 : Oom.Holds false q494) => have q502 := (Oom.fuse_pos _ _ _ _ _ _ q501 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q496 q498 :); (q495 q502 :) :);
                       (Oom.pivot _ _ (fun (q497 : Oom.Miss false q494) => q492 q497) q503 :)
                     have q506 := And.right (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q14))
                     have q507 := @Eq.refl ℕ (@Finset.sum (Pin α) ℕ _ (@univ (Pin α) (Fintype.ofFinite (Pin α))) (fun i => 0))
                     have q508 := Oom.eq_le (tally fun (i : Pin α) => OfNat.ofNat (nat_lit 0)) _ q507
                     have q509 := @Eq.refl ℕ (Nat.card (Pin α) * peak fun (i : Pin α) => OfNat.ofNat (nat_lit 0))
                     have q510 := And.right (And.right (Oom.Laws.L_mulRow_up _ _ _ q509))
                     have q512 := Oom.Laws.L_leRow _ _ (peak_le (fun (q511 : Pin α) => Nat.le_refl 0))
                     have q513 := Oom.fuse_cancel _ _ _ _ _ _ q300 (Oom.L (peak fun (i : Pin α) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q514 := Oom.fuse_both _ _ _ _ _ _ q513 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q515 := Oom.fuse_neg _ _ _ _ _ _ q514 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q304
                     have q516 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) (Oom.L (peak fun (i : Pin α) => OfNat.ofNat (nat_lit 0))) (Oom.dot (Int.ofNat (nat_lit 1))
                       (Oom.L (OfNat.ofNat (nat_lit 0))) Oom.dotZ)))) _ q512 q515
                     have q517 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L (peak fun (i : Pin α) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q518 := Oom.fuse_both _ _ _ _ _ _ q517 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q519 := Oom.fuse_pos _ _ _ _ _ _ q518 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q516)
                     let q520 := Oom.L (Nat.card (Pin α) * peak fun (i : Pin α) => OfNat.ofNat (nat_lit 0))
                     let q521 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q520 Oom.dotZ)
                     have q522 := Oom.FM.Forward.constImp (Oom.Miss false q521) _ q519
                     have q523 := Oom.FM.Forward.lift2 (Oom.Miss false q521) _ _ q510 (@Oom.FM.Forward.trivialImp _) q522
                     have q524 := Oom.fuse_cancel _ _ _ _ _ _ q38 q520 (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q525 := Oom.fuse_both _ _ _ _ _ _ q524 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                     have q526 := Oom.fuse_pos _ _ _ _ _ _ q525 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q523)
                     have q527 := Oom.fuse_left _ _ _ _ _ _ q179 q520 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q528 := Oom.fuse_cancel _ _ _ _ _ _ q527 (@Oom.L (@Finset.sum (Pin α) ℕ _ (@univ (Pin α) (Fintype.ofFinite (Pin α))) (fun i => 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q529 := Oom.fuse_both _ _ _ _ _ _ q528 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                     have q530 := Oom.fuse_neg _ _ _ _ _ _ q529 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q526
                     have q531 := @Oom.sum_bound (Pin α) (Fintype.ofFinite (Pin α)) (fun i => 0)
                     have q532 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (@Oom.L (@Finset.sum (Pin α) ℕ _ (@univ (Pin α) (Fintype.ofFinite (Pin α))) (fun i => 0))) (Oom.dot
                       (Int.ofNat 1) q520 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q531) q530
                     have q533 := Oom.fuse_cancel _ _ _ _ _ _ q38 (@Oom.L (@Finset.sum (Pin α) ℕ _ (@univ (Pin α) (Fintype.ofFinite (Pin α))) (fun i => 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q534 := Oom.fuse_both _ _ _ _ _ _ q533 Oom.dotU (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 0) rfl
                     have q535 := Oom.fuse_pos _ _ _ _ _ _ q534 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q532)
                     have q536 := Oom.fuse_left _ _ _ _ _ _ q179 (@Oom.L (@Finset.sum (Pin α) ℕ _ (@univ (Pin α) (Fintype.ofFinite (Pin α))) (fun i => 0))) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q537 := Oom.fuse_cancel _ _ _ _ _ _ q536 (Oom.L (tally fun (i : Pin α) => OfNat.ofNat (nat_lit 0))) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q538 := Oom.fuse_both _ _ _ _ _ _ q537 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                     have q539 := Oom.fuse_neg _ _ _ _ _ _ q538 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q535
                     have q540 := Oom.FM.Forward.lift1 (@Oom.Miss false (@Oom.dot (Int.ofNat 0) Oom.dotU (@Oom.dot (Int.negSucc 0) (Oom.L (tally fun (i : Pin α) => OfNat.ofNat (nat_lit 0))) (@Oom.dot (Int.ofNat 1) (@Oom.L (@Finset.sum
                       (Pin α) ℕ _ (@univ (Pin α) (Fintype.ofFinite (Pin α))) (fun i => 0))) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q508) q539
                     have q541 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L (tally fun (i : Pin α) => OfNat.ofNat (nat_lit 0))) (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q542 := Oom.fuse_both _ _ _ _ _ _ q541 Oom.dotU (Int.ofNat 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q543 := Oom.fuse_pos _ _ _ _ _ _ q542 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q540)
                     have q544 := Oom.FM.Forward.constImp (Oom.Miss false q494) _ q543
                     have q545 := Oom.FM.Forward.lift2 (Oom.Miss false q494) _ _ (And.right q506) (@Oom.FM.Forward.trivialImp _) q544
                     let q547 := Oom.L q2
                     let q548 := Oom.dot (Int.negSucc 0) q547 Oom.dotZ
                     let q552 := Oom.L (1 + n)
                     let q553 := Oom.dot (Int.negSucc 0) q552 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) Oom.dotZ)
                     let q554 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q547 q553)
                     let q557 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q552 Oom.dotZ)
                     have q559 := fun (q551 : Oom.Miss false q554) (q555 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) Oom.dotZ)) :)) (q556 : Oom.Miss false q557) =>
                       Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q547 _ q553 _ (@Oom.Order.step _ _ _ q552 _ _ rfl) rfl) q551) q555 q556
                     have q560 := Oom.fuse_left _ _ _ _ _ _ q179 (Oom.L (2 ^ 24) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q561 := Oom.fuse_left _ _ _ _ _ _ q560 q552 (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q562 := Oom.fuse_cancel _ _ _ _ _ _ q561 q547 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                     have q563 := Oom.fuse_both _ _ _ _ _ _ q562 Oom.dotU (Int.ofNat 0) (Int.negSucc 23) (Int.ofNat 24) rfl
                     have q564 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.V 24) (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q565 := Oom.fuse_both _ _ _ _ _ _ q564 Oom.dotU (Int.ofNat 24) (Int.negSucc 23) (Int.ofNat 0) rfl
                     have q566 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 23) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V 24) Oom.dotZ)) (And.right (Oom.Laws.V_num _ _ (@Eq.refl ℕ 24)))
                     have q567 := Oom.fuse_pos _ _ _ _ _ _ q565 rfl rfl rfl true _ Oom.miss_zero q566
                     have q568 := Oom.fuse_left _ _ _ _ _ _ q179 (Oom.V 24) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q569 := Oom.fuse_cancel _ _ _ _ _ _ q568 (Oom.L (2 ^ 24) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q570 := Oom.fuse_both _ _ _ _ _ _ q569 Oom.dotU (Int.ofNat 0) (Int.negSucc 23) (Int.ofNat 24) rfl
                     have q571 := Oom.fuse_neg _ _ _ _ _ _ q570 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q567
                     have q572 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 24)) (Oom.dot (Int.negSucc 0) (Oom.V 24) Oom.dotZ))) :) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                       (2 ^ 24 :))) q571
                     have q573 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L (2 ^ 24) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q574 := Oom.fuse_both _ _ _ _ _ _ q573 Oom.dotU (Int.ofNat 24) (Int.negSucc 23) (Int.ofNat 0) rfl
                     have q575 := Oom.fuse_pos _ _ _ _ _ _ q574 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q572)
                     have q576 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + n)))
                     have q577 := Oom.fuse_left _ _ _ _ _ _ q179 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q578 := Oom.fuse_cancel _ _ _ _ _ _ q577 q552 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q579 := Oom.fuse_both _ _ _ _ _ _ q578 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                     have q580 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q581 := Oom.fuse_both _ _ _ _ _ _ q580 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                     have q582 := Oom.fuse_pos _ _ _ _ _ _ q581 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
                     have q583 := Oom.fuse_neg _ _ _ _ _ _ q579 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q582
                     have q584 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q552 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ q576 q583
                     have q585 := Oom.fuse_left _ _ _ _ _ _ q38 (Oom.L (2 ^ 24) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q586 := Oom.fuse_cancel _ _ _ _ _ _ q585 q552 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q587 := Oom.fuse_both _ _ _ _ _ _ q586 Oom.dotU (Int.ofNat 24) (Int.ofNat 0) (Int.ofNat 24) (@Eq.refl ℤ (Int.ofNat 24))
                     have q588 := Oom.fuse_pos _ _ _ _ _ _ q587 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q575 (Oom.FM.Forward.toHolds _ _ q584)
                     have q589 := Oom.fuse_neg _ _ _ _ _ _ q563 rfl rfl rfl false false q588
                     have q590 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 25)
                     have q591 := Oom.fuse_cancel _ _ _ _ _ _ q590 (Oom.L (2 ^ 24) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q592 := Oom.fuse_both _ _ _ _ _ _ q591 Oom.dotU (Int.negSucc 0) (Int.negSucc 23) (Int.negSucc 0) rfl
                     have q593 := Oom.fuse_pos _ _ _ _ _ _ q592 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q572)
                     let q594 := Oom.dot (Int.negSucc 23) Oom.dotU (Oom.dot (Int.ofNat 1) q547 Oom.dotZ)
                     have q595 := Oom.FM.Forward.constImp (Oom.Miss false q594) _ q593
                     have q596 := Oom.fuse_cancel _ _ _ _ _ _ q38 q552 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q597 := Oom.fuse_both _ _ _ _ _ _ q596 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                     have q598 := Oom.fuse_pos _ _ _ _ _ _ q597 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q584)
                     have q599 := Oom.FM.Forward.constImp (Oom.Miss false q594) _ q598
                     have q600 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q559 q589 q595 q599)
                     have q601 := Oom.fuse_cancel _ _ _ _ _ _ q38 q547 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q602 := Oom.fuse_both _ _ _ _ _ _ q601 Oom.dotU (Int.ofNat 24) (Int.negSucc 23) (Int.ofNat 0) rfl
                     have q603 := Oom.fuse_pos _ _ _ _ _ _ q602 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q600
                     have q604 := Oom.fuse_left _ _ _ _ _ _ q179 q547 (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q605 := Oom.fuse_cancel _ _ _ _ _ _ q604 q493 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q606 := Oom.fuse_both _ _ _ _ _ _ q605 Oom.dotU (Int.ofNat 0) (Int.negSucc 23) (Int.ofNat 24) rfl
                     have q607 := Oom.fuse_neg _ _ _ _ _ _ q606 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true true q603
                     have q609 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q13))
                     have q610 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q12))
                     have q612 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q9))
                     have q617 := fun (q614 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q381 q365))) (q615 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q381 Oom.dotZ))) =>
                       And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q8)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q381 _ q365 _ (@Oom.Order.step _ _ _ q362 _ _ rfl) rfl) q614) q615
                     have q619 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (width α + 1))
                     have q625 := fun (q622 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q114 q92))) (q623 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q114 Oom.dotZ))) => And.left
                       (@Oom.Laws.L_mulRow_up _ q3 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q114 _ q92 _ (@Oom.Order.step _ _ _ q91 _ _ rfl) rfl) q622) q623
                     have q626 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q3))
                     have q636 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20)
                     have q637 := Oom.fuse_cancel _ _ _ _ _ _ q636 (Oom.L (2 ^ 24) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q638 := Oom.fuse_both _ _ _ _ _ _ q637 Oom.dotU (Int.ofNat 4) (Int.negSucc 23) (Int.negSucc 0) rfl
                     have q640 := Oom.fuse_left _ _ _ _ _ _ q63 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q641 := Oom.fuse_cancel _ _ _ _ _ _ q640 (Oom.L (2 ^ 24) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q642 := Oom.fuse_both _ _ _ _ _ _ q641 Oom.dotU (Int.ofNat 13) (Int.negSucc 23) (Int.negSucc 10) rfl
                     have q644 := Oom.fuse_left _ _ _ _ _ _ q39 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q645 := Oom.fuse_cancel _ _ _ _ _ _ q644 (Oom.L (2 ^ 24) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q646 := Oom.fuse_both _ _ _ _ _ _ q645 Oom.dotU (Int.ofNat 13) (Int.negSucc 23) (Int.negSucc 10) rfl
                     have q649 := Oom.fuse_cancel _ _ _ _ _ _ q213 (Oom.L (2 ^ 24) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q650 := Oom.fuse_both _ _ _ _ _ _ q649 Oom.dotU (Int.ofNat 2) (Int.negSucc 23) (Int.negSucc 21) rfl
                     have q653 := fun (q628 : (Oom.Miss false (Oom.dot (Int.negSucc 23) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ 24)) Oom.dotZ)) → False :)) (q629 : (Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0)
                       (Oom.L (2 ^ 24)) Oom.dotZ)) → Oom.Miss false q52 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q51)) → Oom.Miss true (Oom.dot (Int.ofNat 13) Oom.dotU (Oom.dot
                       (Int.negSucc 0) (Oom.L (2 ^ 24)) q53)) → Oom.Miss true (Oom.dot (Int.ofNat 13) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q54)) → False :)) (q630 : Oom.Miss false q52) (q631 : Oom.Miss true (Oom.dot
                       (Int.negSucc 10) Oom.dotU q53)) (q632 : Oom.Miss true (Oom.dot (Int.negSucc 10) Oom.dotU q54)) => have q634 := (fun (q633 : (Oom.Miss false (Oom.dot (Int.negSucc 23) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L
                       (2 ^ 24)) Oom.dotZ)) :)) => q628 q633 :); have q648 := (Oom.weaken true false (Int.negSucc 21) (Int.negSucc 0) q51 rfl q630 :); have q652 := (fun (q635 : (Oom.Holds false (Oom.dot (Int.negSucc 23) Oom.dotU (Oom.dot
                       (Int.ofNat 1) (Oom.L (2 ^ 24)) Oom.dotZ)) :)) => have q639 := (Oom.fuse_pos _ _ _ _ _ _ q638 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q635 :);
                       have q643 := (Oom.fuse_pos _ _ _ _ _ _ q642 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q631 q635 :); have q647 := (Oom.fuse_pos _ _ _ _ _ _ q646 (@Eq.refl Bool true) (@Eq.refl Bool true)
                       (@Eq.refl Bool true) true _ q632 q635 :); have q651 := (Oom.fuse_pos _ _ _ _ _ _ q650 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q648 q635 :); (q629 q639 q630 q651 q643 q647 :) :);
                       (Oom.pivot _ _ q634 q652 :)
                     let q655 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q552 q51)
                     have q664 := Oom.fuse_right _ _ _ _ _ _ q38 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q665 := Oom.fuse_cancel _ _ _ _ _ _ q664 q552 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q666 := Oom.fuse_both _ _ _ _ _ _ q665 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                     have q668 := Oom.fuse_cancel _ _ _ _ _ _ q38 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q669 := Oom.fuse_left _ _ _ _ _ _ q668 (Oom.L (2 ^ 24) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q670 := Oom.fuse_cancel _ _ _ _ _ _ q669 q552 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q671 := Oom.fuse_both _ _ _ _ _ _ q670 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                     have q673 := Oom.fuse_left _ _ _ _ _ _ q664 (Oom.L (2 ^ 24) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q674 := Oom.fuse_cancel _ _ _ _ _ _ q673 q552 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q675 := Oom.fuse_both _ _ _ _ _ _ q674 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                     have q677 := Oom.fuse_right _ _ _ _ _ _ q63 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q678 := Oom.fuse_left _ _ _ _ _ _ q677 (Oom.L (2 ^ 24) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q679 := Oom.fuse_cancel _ _ _ _ _ _ q678 q552 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q680 := Oom.fuse_both _ _ _ _ _ _ q679 Oom.dotU (Int.ofNat 13) (Int.ofNat 0) (Int.ofNat 13) (@Eq.refl ℤ (Int.ofNat 13))
                     have q682 := Oom.fuse_right _ _ _ _ _ _ q39 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q683 := Oom.fuse_left _ _ _ _ _ _ q682 (Oom.L (2 ^ 24) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q684 := Oom.fuse_cancel _ _ _ _ _ _ q683 q552 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q685 := Oom.fuse_both _ _ _ _ _ _ q684 Oom.dotU (Int.ofNat 13) (Int.ofNat 0) (Int.ofNat 13) (@Eq.refl ℤ (Int.ofNat 13))
                     have q690 := fun (q654 : Oom.Miss false q655 → False) (q656 : (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) Oom.dotZ)) → Oom.Miss false q557 → Oom.Miss true (Oom.dot
                       (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) q552 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q48))) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q553) → Oom.Miss true (Oom.dot (Int.ofNat 13) Oom.dotU (Oom.dot
                       (Int.negSucc 0) q552 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q28))) → Oom.Miss true (Oom.dot (Int.ofNat 13) Oom.dotU (Oom.dot (Int.negSucc 0) q552 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) (Oom.dot (Int.ofNat 1)
                       (Oom.L 1) Oom.dotZ)))) → False :)) (q657 : (Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) Oom.dotZ)) :)) (q658 : Oom.Miss false q52) (q659 : (Oom.Miss true (Oom.dot
                       (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q51)) :)) (q660 : (Oom.Miss true (Oom.dot (Int.ofNat 13) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q53)) :)) (q661 : (Oom.Miss true (Oom.dot
                       (Int.ofNat 13) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) q54)) :)) => have q687 := (Oom.weaken false true (Int.negSucc 0) (Int.ofNat 4) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) Oom.dotZ :) rfl q657 :);
                       have q688 := (fun (q663 : Oom.Holds false q655) => have q667 := (Oom.fuse_pos _ _ _ _ _ _ q666 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q658 q663 :);
                       have q672 := (Oom.fuse_pos _ _ _ _ _ _ q671 rfl rfl rfl true _ q657 q663 :); have q676 := (Oom.fuse_pos _ _ _ _ _ _ q675 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q659 q663 :);
                       have q681 := (Oom.fuse_pos _ _ _ _ _ _ q680 rfl rfl rfl true _ q660 q663 :); have q686 := (Oom.fuse_pos _ _ _ _ _ _ q685 rfl rfl rfl true _ q661 q663 :); (q656 q687 q667 q672 q676 q681 q686 :) :);
                       (Oom.pivot _ _ (fun (q662 : Oom.Miss false q655) => q654 q662) q688 :)
                     have q691 := And.right (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ (1 + n)))
                     let q694 := Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) q547 q48)
                     let q695 := Oom.dot (Int.ofNat 2) Oom.dotU q548
                     let q696 := Oom.dot (Int.negSucc 0) q547 q28
                     let q697 := Oom.dot (Int.negSucc 0) q547 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)
                     have q707 := Oom.fuse_left _ _ _ _ _ _ q38 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q708 := Oom.fuse_right _ _ _ _ _ _ q707 (Oom.L (2 ^ 24) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q709 := Oom.fuse_right _ _ _ _ _ _ q708 q552 (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q710 := Oom.fuse_cancel _ _ _ _ _ _ q709 q547 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                     have q711 := Oom.fuse_both _ _ _ _ _ _ q710 Oom.dotU (Int.ofNat 4) (Int.ofNat 0) (Int.ofNat 4) rfl
                     have q713 := Oom.fuse_right _ _ _ _ _ _ q38 (Oom.L (2 ^ 24) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q714 := Oom.fuse_right _ _ _ _ _ _ q713 q552 (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q715 := Oom.fuse_cancel _ _ _ _ _ _ q714 q547 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                     have q716 := Oom.fuse_both _ _ _ _ _ _ q715 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                     have q718 := Oom.fuse_right _ _ _ _ _ _ q63 (Oom.L (2 ^ 24) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q719 := Oom.fuse_right _ _ _ _ _ _ q718 q552 (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q720 := Oom.fuse_cancel _ _ _ _ _ _ q719 q547 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                     have q721 := Oom.fuse_both _ _ _ _ _ _ q720 Oom.dotU (Int.ofNat 13) (Int.ofNat 0) (Int.ofNat 13) (@Eq.refl ℤ (Int.ofNat 13))
                     have q723 := Oom.fuse_right _ _ _ _ _ _ q39 (Oom.L (2 ^ 24) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q724 := Oom.fuse_right _ _ _ _ _ _ q723 q552 (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q725 := Oom.fuse_cancel _ _ _ _ _ _ q724 q547 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                     have q726 := Oom.fuse_both _ _ _ _ _ _ q725 Oom.dotU (Int.ofNat 13) (Int.ofNat 0) (Int.ofNat 13) (@Eq.refl ℤ (Int.ofNat 13))
                     have q729 := fun (q692 : (Oom.Miss false q554 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) Oom.dotZ)) → Oom.Miss false q557 → False :))
                       (q693 : Oom.Miss true q694 → Oom.Miss true q695 → Oom.Miss true (Oom.dot (Int.ofNat 13) Oom.dotU q696) → Oom.Miss true (Oom.dot (Int.ofNat 13) Oom.dotU q697) → False) (q698 : (Oom.Miss false (Oom.dot
                       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) Oom.dotZ)) :)) (q699 : Oom.Miss false q557) (q700 : (Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.negSucc 0) q552 (Oom.dot
                       (Int.negSucc 0) (Oom.L (2 ^ 24)) q48))) :)) (q701 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU q553)) (q702 : (Oom.Miss true (Oom.dot (Int.ofNat 13) Oom.dotU (Oom.dot (Int.negSucc 0) q552 (Oom.dot (Int.negSucc 0)
                       (Oom.L (2 ^ 24)) q28))) :)) (q703 : (Oom.Miss true (Oom.dot (Int.ofNat 13) Oom.dotU (Oom.dot (Int.negSucc 0) q552 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ 24)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) :)) =>
                       have q705 := (fun (q704 : Oom.Miss false q554) => q692 q704 q698 q699 :); have q728 := (fun (q706 : Oom.Holds false q554) => have q712 := (Oom.fuse_pos _ _ _ _ _ _ q711 rfl rfl rfl true _ q700 q706 :);
                       have q717 := (Oom.fuse_pos _ _ _ _ _ _ q716 rfl rfl rfl true _ q701 q706 :); have q722 := (Oom.fuse_pos _ _ _ _ _ _ q721 rfl rfl rfl true _ q702 q706 :);
                       have q727 := (Oom.fuse_pos _ _ _ _ _ _ q726 rfl rfl rfl true _ q703 q706 :); (q693 q712 q717 q722 q727 :) :); (Oom.pivot _ _ q705 q728 :)
                     let q732 := Oom.dot (Int.ofNat 6) Oom.dotU q696
                     let q733 := Oom.dot (Int.ofNat 6) Oom.dotU q697
                     have q743 := Oom.fuse_left _ _ _ _ _ _ q39 q547 (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q744 := Oom.fuse_cancel _ _ _ _ _ _ q743 (Oom.L 2048) (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q745 := Oom.fuse_both _ _ _ _ _ _ q744 Oom.dotU (Int.ofNat 2) (Int.ofNat 11) (Int.ofNat 13) rfl
                     have q747 := Oom.fuse_left _ _ _ _ _ _ q63 q547 (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q748 := Oom.fuse_cancel _ _ _ _ _ _ q747 (Oom.L 2048) (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q749 := Oom.fuse_both _ _ _ _ _ _ q748 Oom.dotU (Int.ofNat 2) (Int.ofNat 11) (Int.ofNat 13) rfl
                     have q752 := fun (q730 : Oom.Miss false (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2048) Oom.dotZ)) → False)
                       (q731 : Oom.Miss true q694 → Oom.Miss true q695 → Oom.Miss true q732 → Oom.Miss true q733 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 2048) q697)) → Oom.Miss true (Oom.dot
                       (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 2048) q696)) → False) (q734 : Oom.Miss true q694) (q735 : Oom.Miss true q695) (q736 : Oom.Miss true (Oom.dot (Int.ofNat 13) Oom.dotU q696)) (q737 : Oom.Miss true
                       (Oom.dot (Int.ofNat 13) Oom.dotU q697)) => have q739 := (fun (q738 : Oom.Miss false (Oom.dot (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2048) Oom.dotZ))) => q730 q738 :);
                       have q741 := (Oom.weaken true true (Int.ofNat 6) (Int.ofNat 13) q696 rfl q736 :); have q742 := (Oom.weaken true true (Int.ofNat 6) (Int.ofNat 13) q697 rfl q737 :); have q751 := (fun (q740 : Oom.Holds false (Oom.dot
                       (Int.ofNat 11) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2048) Oom.dotZ))) => have q746 := (Oom.fuse_pos _ _ _ _ _ _ q745 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q737 q740 :);
                       have q750 := (Oom.fuse_pos _ _ _ _ _ _ q749 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q736 q740 :); (q731 q734 q735 q741 q742 q746 q750 :) :); (Oom.pivot _ _ q739 q751 :)
                     let q754 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q91 (Oom.dot (Int.ofNat 1) (Oom.L 2048) q548))
                     have q765 := Oom.fuse_right _ _ _ _ _ _ q39 q547 (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q766 := Oom.fuse_right _ _ _ _ _ _ q765 (Oom.L 2048) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q767 := Oom.fuse_cancel _ _ _ _ _ _ q766 q91 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q768 := Oom.fuse_both _ _ _ _ _ _ q767 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                     have q770 := Oom.fuse_right _ _ _ _ _ _ q63 q547 (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q771 := Oom.fuse_right _ _ _ _ _ _ q770 (Oom.L 2048) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q772 := Oom.fuse_cancel _ _ _ _ _ _ q771 q91 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q773 := Oom.fuse_both _ _ _ _ _ _ q772 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                     have q776 := fun (q753 : Oom.Miss true q694 → Oom.Miss true q695 → Oom.Miss true q732 → Oom.Miss true q733 → Oom.Miss true q754 → False) (q755 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                       (Int.negSucc 0) q91 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q91 q28)) → False) (q756 : Oom.Miss true q694) (q757 : Oom.Miss true q695)
                       (q758 : Oom.Miss true q732) (q759 : Oom.Miss true q733) (q760 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 2048) q697))) (q761 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                       (Int.ofNat 1) (Oom.L 2048) q696))) => have q763 := (fun (q762 : Oom.Miss true q754) => q753 q756 q757 q758 q759 q762 :); have q775 := (fun (q764 : Oom.Holds true q754) =>
                       have q769 := (Oom.fuse_pos _ _ _ _ _ _ q768 rfl rfl rfl false _ q760 q764 :); have q774 := (Oom.fuse_pos _ _ _ _ _ _ q773 rfl rfl rfl false _ q761 q764 :); (q755 q769 q774 :) :); (Oom.pivot _ _ q763 q775 :)
                     let q778 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q114 q548)
                     have q788 := Oom.fuse_right _ _ _ _ _ _ q38 q547 (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q789 := Oom.fuse_left _ _ _ _ _ _ q788 (Oom.L 2048) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q790 := Oom.fuse_left _ _ _ _ _ _ q789 q91 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q791 := Oom.fuse_cancel _ _ _ _ _ _ q790 q114 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                     have q792 := Oom.fuse_both _ _ _ _ _ _ q791 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q795 := Oom.fuse_cancel _ _ _ _ _ _ q788 q114 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q796 := Oom.fuse_both _ _ _ _ _ _ q795 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                     have q799 := fun (q777 : Oom.Miss true q778 → Oom.Miss true q694 → Oom.Miss true q695 → Oom.Miss true q732 → Oom.Miss true q733 → False) (q779 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                       (Int.negSucc 0) q114 q92)) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q114 Oom.dotZ)) → False) (q780 : Oom.Miss true q694) (q781 : Oom.Miss true q695) (q782 : Oom.Miss true q732)
                       (q783 : Oom.Miss true q733) (q784 : Oom.Miss true q754) => have q786 := (fun (q785 : Oom.Miss true q778) => q777 q785 q780 q781 q782 q783 :); have q794 := (Oom.weaken true true (Int.ofNat 0)
                       (Int.ofNat 2) q548 rfl q781 :); have q798 := (fun (q787 : Oom.Holds true q778) => have q793 := (Oom.fuse_pos _ _ _ _ _ _ q792 rfl rfl rfl false _ q784 q787 :); have q797 := (Oom.fuse_pos _ _ _ _ _ _ q796
                       (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q794 q787 :); (q779 q793 q797 :) :); (Oom.pivot _ _ q786 q798 :)
                     let q802 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q137 q548)
                     have q810 := Oom.fuse_left _ _ _ _ _ _ q38 q547 (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q811 := Oom.fuse_right _ _ _ _ _ _ q810 q114 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q812 := Oom.fuse_cancel _ _ _ _ _ _ q811 q137 (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q813 := Oom.fuse_both _ _ _ _ _ _ q812 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                     have q817 := fun (q800 : Oom.Miss false q138 → False) (q801 : Oom.Miss true q802 → Oom.Miss true q694 → Oom.Miss true q695 → Oom.Miss true q732 → Oom.Miss true q733 → False) (q803 : Oom.Miss true q778)
                       (q804 : Oom.Miss true q694) (q805 : Oom.Miss true q695) (q806 : Oom.Miss true q732) (q807 : Oom.Miss true q733) => have q815 := (fun (q809 : Oom.Holds false q138) =>
                       have q814 := (Oom.fuse_pos _ _ _ _ _ _ q813 rfl rfl rfl true _ q803 q809 :); (q801 q814 q804 q805 q806 q807 :) :); (Oom.pivot _ _ (fun (q808 : Oom.Miss false q138) => q800 q808) q815 :)
                     let q820 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q161 q548)
                     have q828 := Oom.fuse_left _ _ _ _ _ _ q171 q547 (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q829 := Oom.fuse_cancel _ _ _ _ _ _ q828 q161 (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q830 := Oom.fuse_both _ _ _ _ _ _ q829 Oom.dotU (Int.ofNat 3) (Int.ofNat 1) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                     have q834 := fun (q818 : Oom.Miss false q162 → False) (q819 : Oom.Miss true q802 → Oom.Miss true q820 → Oom.Miss true q695 → Oom.Miss true q732 → Oom.Miss true q733 → False) (q821 : Oom.Miss true q802)
                       (q822 : Oom.Miss true q694) (q823 : Oom.Miss true q695) (q824 : Oom.Miss true q732) (q825 : Oom.Miss true q733) => have q832 := (fun (q827 : Oom.Holds false q162) => have q831 := (Oom.fuse_pos _ _ _ _ _ _ q830
                       (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q822 q827 :); (q819 q821 q831 q823 q824 q825 :) :); (Oom.pivot _ _ (fun (q826 : Oom.Miss false q162) => q818 q826) q832 :)
                     have q847 := fun (q835 : Oom.Miss false (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ)) → False) (q836 : Oom.Miss true q802 → Oom.Miss true q820 → Oom.Miss true q695 → Oom.Miss true
                       (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) q696)) → Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) q697)) → False) (q837 : Oom.Miss true q802)
                       (q838 : Oom.Miss true q820) (q839 : Oom.Miss true q695) (q840 : Oom.Miss true q732) (q841 : Oom.Miss true q733) => have q843 := (fun (q842 : Oom.Miss false (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0)
                       (Oom.L 4) Oom.dotZ))) => q835 q842 :); have q846 := (fun (q844 : Oom.Holds false (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 4) Oom.dotZ))) => q836 q837 q838 q839 (@Oom.fuse_pos _ _ _ _ _ q732
                       (@Oom.fuse_both _ _ _ _ _ q696 (@Oom.fuse_cancel _ _ _ q696 _ q696 q747 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q840 q844)
                       (@Oom.fuse_pos _ _ _ _ _ q733 (@Oom.fuse_both _ _ _ _ _ q697 (@Oom.fuse_cancel _ _ _ q697 _ q697 q743 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ rfl) (@Eq.refl Bool true) (@Eq.refl Bool true)
                       (@Eq.refl Bool true) _ _ q841 q844) :); (Oom.pivot _ _ q843 q846 :)
                     let q849 := Oom.dot (Int.ofNat 1) (Oom.L 4) q548
                     let q850 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q341 q849)
                     have q860 := Oom.fuse_right _ _ _ _ _ _ q770 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q861 := Oom.fuse_cancel _ _ _ _ _ _ q860 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q862 := Oom.fuse_both _ _ _ _ _ _ q861 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                     have q864 := Oom.fuse_right _ _ _ _ _ _ q765 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q865 := Oom.fuse_cancel _ _ _ _ _ _ q864 q341 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q866 := Oom.fuse_both _ _ _ _ _ _ q865 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.ofNat 4) (@Eq.refl ℤ (Int.ofNat 4))
                     have q869 := fun (q848 : Oom.Miss true q802 → Oom.Miss true q820 → Oom.Miss true q850 → Oom.Miss true q695 → False) (q851 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                       (Int.negSucc 0) q341 q28)) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q341 (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ))) → False) (q852 : Oom.Miss true q802) (q853 : Oom.Miss true q820)
                       (q854 : Oom.Miss true q695) (q855 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 4) q696))) (q856 : Oom.Miss true (Oom.dot (Int.ofNat 4) Oom.dotU (Oom.dot (Int.ofNat 1)
                       (Oom.L 4) q697))) => have q858 := (fun (q857 : Oom.Miss true q850) => q848 q852 q853 q857 q854 :); have q868 := (fun (q859 : Oom.Holds true q850) => have q863 := (Oom.fuse_pos _ _ _ _ _ _ q862 (@Eq.refl Bool true)
                       (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q855 q859 :); have q867 := (Oom.fuse_pos _ _ _ _ _ _ q866 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q856 q859 :); (q851 q863 q867 :) :);
                       (Oom.pivot _ _ q858 q868 :)
                     have q878 := Oom.fuse_left _ _ _ _ _ _ q810 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q879 := Oom.fuse_right _ _ _ _ _ _ q878 q341 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q880 := Oom.fuse_cancel _ _ _ _ _ _ q879 q362 (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q881 := Oom.fuse_both _ _ _ _ _ _ q880 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                     have q885 := fun (q870 : Oom.Miss false q363 → False) (q871 : Oom.Miss true q802 → Oom.Miss true q820 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q362 q849)) → Oom.Miss true q695 → False)
                       (q872 : Oom.Miss true q802) (q873 : Oom.Miss true q820) (q874 : Oom.Miss true q850) (q875 : Oom.Miss true q695) => have q883 := (fun (q877 : Oom.Holds false q363) =>
                       have q882 := (Oom.fuse_pos _ _ _ _ _ _ q881 rfl rfl rfl true _ q874 q877 :); (q871 q872 q873 q882 q875 :) :); (Oom.pivot _ _ (fun (q876 : Oom.Miss false q363) => q870 q876) q883 :)
                     let q887 := Oom.dot (Int.ofNat 1) q381 q548
                     let q888 := Oom.dot (Int.ofNat 3) Oom.dotU q887
                     have q897 := Oom.fuse_left _ _ _ _ _ _ q788 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q898 := Oom.fuse_left _ _ _ _ _ _ q897 q362 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q899 := Oom.fuse_cancel _ _ _ _ _ _ q898 q381 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q900 := Oom.fuse_both _ _ _ _ _ _ q899 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                     have q904 := fun (q886 : Oom.Miss true q802 → Oom.Miss true q888 → Oom.Miss true q820 → False) (q889 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q381 q365)) → Oom.Miss false (Oom.dot
                       (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q381 Oom.dotZ)) → False) (q890 : Oom.Miss true q802) (q891 : Oom.Miss true q820) (q892 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot
                       (Int.ofNat 1) q362 q849))) (q893 : Oom.Miss true q695) => have q895 := (fun (q894 : Oom.Miss true q888) => q886 q890 q894 q891 :); have q903 := (fun (q896 : Oom.Holds true q888) =>
                       have q901 := (Oom.fuse_pos _ _ _ _ _ _ q900 rfl rfl rfl false _ q892 q896 :); (q889 q901 (@Oom.fuse_pos _ _ _ _ q888 q695 (@Oom.fuse_both _ _ _ _ q887 q548 (@Oom.fuse_cancel _ _ _ _ q548 q548 q788 q381 _ _ (@Eq.refl ℤ
                       (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q893 q896) :) :); (Oom.pivot _ _ q895 q903 :)
                     let q906 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q402 q548)
                     let q907 := Oom.dot (Int.ofNat 2) Oom.dotU q887
                     have q916 := Oom.fuse_left _ _ _ _ _ _ q788 q161 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q917 := Oom.fuse_cancel _ _ _ _ _ _ q916 q402 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q918 := Oom.fuse_both _ _ _ _ _ _ q917 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                     have q920 := Oom.fuse_left _ _ _ _ _ _ q788 q381 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q921 := Oom.fuse_cancel _ _ _ _ _ _ q920 q402 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q922 := Oom.fuse_both _ _ _ _ _ _ q921 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 3) rfl
                     have q925 := fun (q905 : Oom.Miss true q802 → Oom.Miss true q906 → Oom.Miss true q907 → False) (q908 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q402 (Oom.dot
                       (Int.ofNat 1) q161 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q402 q382)) → False) (q909 : Oom.Miss true q802) (q910 : Oom.Miss true q888) (q911 : Oom.Miss true q820) =>
                       have q913 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 3) q887 rfl q910 :); have q914 := (fun (q912 : Oom.Miss true q906) => q905 q909 q912 q913 :); have q924 := (fun (q915 : Oom.Holds true q906) =>
                       have q919 := (Oom.fuse_pos _ _ _ _ _ _ q918 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q911 q915 :); have q923 := (Oom.fuse_pos _ _ _ _ _ _ q922 (@Eq.refl Bool true) (@Eq.refl Bool true)
                       (@Eq.refl Bool true) false _ q910 q915 :); (q908 q919 q923 :) :); (Oom.pivot _ _ q914 q924 :)
                     have q933 := Oom.fuse_right _ _ _ _ _ _ q810 q402 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q934 := Oom.fuse_cancel _ _ _ _ _ _ q933 q425 (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q935 := Oom.fuse_both _ _ _ _ _ _ q934 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                     have q939 := fun (q926 : Oom.Miss false q426 → False) (q927 : Oom.Miss true q802 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q425 q548)) → Oom.Miss true q907 → False)
                       (q928 : Oom.Miss true q802) (q929 : Oom.Miss true q906) (q930 : Oom.Miss true q907) => have q937 := (fun (q932 : Oom.Holds false q426) => have q936 := (Oom.fuse_pos _ _ _ _ _ _ q935 (@Eq.refl Bool true)
                       (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q929 q932 :); (q927 q928 q936 q930 :) :); (Oom.pivot _ _ (fun (q931 : Oom.Miss false q426) => q926 q931) q937 :)
                     let q941 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q456 q548)
                     have q949 := Oom.fuse_left _ _ _ _ _ _ q788 q425 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q950 := Oom.fuse_cancel _ _ _ _ _ _ q949 q456 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q951 := Oom.fuse_both _ _ _ _ _ _ q950 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                     have q955 := fun (q940 : Oom.Miss true q802 → Oom.Miss true q941 → False) (q942 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q456 (Oom.dot (Int.ofNat 1) q425 Oom.dotZ))) → Oom.Miss false
                       (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q456 q382)) → False) (q943 : Oom.Miss true q802) (q944 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q425 q548)))
                       (q945 : Oom.Miss true q907) => have q947 := (fun (q946 : Oom.Miss true q941) => q940 q943 q946 :); have q954 := (fun (q948 : Oom.Holds true q941) => have q952 := (Oom.fuse_pos _ _ _ _ _ _ q951 (@Eq.refl Bool true)
                       (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q944 q948 :); (q942 q952 (@Oom.fuse_pos _ _ _ _ q941 q907 (@Oom.fuse_both _ _ _ _ _ q887 (@Oom.fuse_cancel _ _ _ q382 q548 q887 q920 q456 _ _ (@Eq.refl ℤ
                       (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 2))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q945 q948) :) :); (Oom.pivot _ _ q947 q954 :)
                     let q957 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q473 q548)
                     have q963 := Oom.fuse_left _ _ _ _ _ _ q788 q137 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q964 := Oom.fuse_cancel _ _ _ _ _ _ q963 q473 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q965 := Oom.fuse_both _ _ _ _ _ _ q964 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                     have q967 := Oom.fuse_left _ _ _ _ _ _ q788 q456 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q968 := Oom.fuse_cancel _ _ _ _ _ _ q967 q473 (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q969 := Oom.fuse_both _ _ _ _ _ _ q968 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                     have q973 := fun (q956 : Oom.Miss true q957 → False) (q958 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q473 (Oom.dot (Int.ofNat 1) q137 Oom.dotZ))) → Oom.Miss false (Oom.dot
                       (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q473 (Oom.dot (Int.ofNat 1) q456 Oom.dotZ))) → False) (q959 : Oom.Miss true q802) (q960 : Oom.Miss true q941) => have q971 := (fun (q962 : Oom.Holds true q957) =>
                       have q966 := (Oom.fuse_pos _ _ _ _ _ _ q965 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q959 q962 :); have q970 := (Oom.fuse_pos _ _ _ _ _ _ q969 (@Eq.refl Bool true) (@Eq.refl Bool true)
                       (@Eq.refl Bool true) false _ q960 q962 :); (q958 q966 q970 :) :); (Oom.pivot _ _ (fun (q961 : Oom.Miss true q957) => q956 q961) q971 :)
                     have q979 := Oom.fuse_right _ _ _ _ _ _ q810 q473 (Int.ofNat 1) (Int.ofNat 1) rfl
                     have q980 := Oom.fuse_cancel _ _ _ _ _ _ q979 q493 (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q981 := Oom.fuse_both _ _ _ _ _ _ q980 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                     have q985 := fun (q974 : Oom.Miss false q494 → False) (q975 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q493 q548)) → False) (q976 : Oom.Miss true q957) => have q983 := (fun
                       (q978 : Oom.Holds false q494) => have q982 := (Oom.fuse_pos _ _ _ _ _ _ q981 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q976 q978 :); (q975 q982 :) :);
                       (Oom.pivot _ _ (fun (q977 : Oom.Miss false q494) => q974 q977) q983 :)
                     have q1001 := Oom.fuse_cancel _ _ _ _ _ _ q20 q27 (Int.ofNat 1) (Int.negSucc 0) rfl
                     have q1002 := Oom.fuse_cancel _ _ _ _ _ _ q1001 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q1003 := Oom.fuse_both _ _ _ _ _ _ q1002 Oom.dotU (Int.negSucc 10) (Int.ofNat 0) (Int.negSucc 0) rfl
                     have q1005 := Oom.fuse_right _ _ _ _ _ _ q39 q27 (Int.negSucc 0) (Int.negSucc 0) rfl
                     have q1006 := Oom.fuse_cancel _ _ _ _ _ _ q1005 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                     have q1007 := Oom.fuse_both _ _ _ _ _ _ q1006 Oom.dotU (Int.negSucc 10) (Int.ofNat 0) (Int.negSucc 10) (@Eq.refl ℤ (Int.negSucc 10))
                     have q1012 := fun (q995 : Oom.Miss false q243 → False) (q996 : Oom.Miss false q52 → Oom.Miss true (Oom.dot (Int.negSucc 10) Oom.dotU q53) → Oom.Miss true (Oom.dot (Int.negSucc 10) Oom.dotU q54) → False)
                       (q997 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q27 Oom.dotZ))) (q998 : Oom.Miss true (Oom.dot (Int.negSucc 10) Oom.dotU (Oom.dot (Int.negSucc 0) q27 (Oom.dot (Int.ofNat 1)
                       (Oom.L 1) Oom.dotZ)))) => have q1010 := (fun (q1000 : Oom.Holds false q243) => have q1004 := (Oom.fuse_pos _ _ _ _ _ _ q1003 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
                       (Int.negSucc 0) rfl) q1000 :); have q1008 := (Oom.fuse_pos _ _ _ _ _ _ q1007 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q998 q1000 :); (q996 (@Oom.fuse_pos _ _ _ q52 q243 _ q248
                       (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ q997 q1000) q1004 q1008 :) :); (Oom.pivot _ _ (fun (q999 : Oom.Miss false q243) => q995 q999) q1010 :)
                     have q1014 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                     have q1016 := fun (q1 : Nat.lt q2 q14) => have q550 := (fun (q546 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q493 q548))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _
                       (@Oom.Order.step _ _ q547 q493 _ q548 rfl) q546) :); have q608 := (Oom.combine _ _ _ q505 q545 (Oom.FM.Forward.lift1 _ _ q550 q607) :); have q611 := (Oom.combine _ _ _ q471 (Oom.combine _ _ _ q491 q608 q609) q610 :);
                       have q613 := (Oom.combine _ _ _ q423 (Oom.combine _ _ _ q439 q454 q611) q612 :); have q618 := (Oom.combine _ _ _ q378 q379 (Oom.combine _ _ _ q400 q613 q617) :); have q620 := (Oom.combine _ _ _ q338 q339
                       (Oom.combine _ _ _ q360 q618 (And.left q619)) :); have q621 := (Oom.combine _ _ _ q153 q159 (Oom.combine _ _ _ q177 q326 q620) :); have q627 := (Oom.combine _ _ _ q112 (Oom.combine _ _ _ q135 q621 q625) q626 :);
                       have q986 := (Oom.combine _ _ _ q973 (Oom.combine _ _ _ q985 q545 q550) q609 :); have q987 := (Oom.combine _ _ _ q939 q454 (Oom.combine _ _ _ q955 q986 q610) :); have q988 := (Oom.combine _ _ _ q904
                       (Oom.combine _ _ _ q925 q987 q612) q617 :); have q989 := (Oom.combine _ _ _ q869 (Oom.combine _ _ _ q885 q379 q988) (And.left q619) :); have q990 := (Oom.combine _ _ _ q834 q326 (Oom.combine _ _ _ q847 q339 q989) :);
                       have q991 := (Oom.combine _ _ _ q799 (Oom.combine _ _ _ q817 q159 q990) q625 :); have q992 := (Oom.combine _ _ _ q752 q89 (Oom.combine _ _ _ q776 q991 q626) :); have q993 := (Oom.combine _ _ _ q690 q691
                       (Oom.combine _ _ _ q729 q559 q992) :); have q994 := (Oom.combine _ _ _ q74 (Oom.combine _ _ _ q88 q89 q627) (Oom.combine _ _ _ q653 q572 q993) :); have q1013 := (Oom.combine _ _ _ q1012 q245
                       (Oom.combine _ _ _ q653 q572 q993) :); (Oom.combine _ _ _ q25 (Oom.combine _ _ _ q46 q994 q1013) q1014 :)
                     exact Nat.le_of_not_gt q1016)

/-- Decoding lets us replace summation over a bus by summation over bit vectors. -/
theorem sum_dec {M : Type*} [AddCommMonoid M] [Fintype α] (f : Option α → M)
    (zero : f none = 0) :
    ∑ u, f (dec h u) = ∑ a, f (some a) := by
  symm
  apply Fintype.sum_of_injective _ (enc_injective h)
  · intro u hu
    cases e : dec h u with
    | none => exact zero
    | some a => exact False.elim (hu ⟨a, ((dec_eq h).mp e).symm⟩)
  · simp

end OAI.NumberTheory.HeckeWeil.Flats
