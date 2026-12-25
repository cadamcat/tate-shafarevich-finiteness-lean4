-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Tally.Basic
public import OAI.NumberTheory.RankCircuits.Trop

/-!
# Bounds principle for sums

Lift inequalities, including approximate ones.
-/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Tally

open Growth
open Summator (Valid mass)

universe u v
variable {K : Type u} [Field K] [LinearOrder K] {ι : Sort v}

/-- A sum operator for which every valid function is, somewhere,
at least its average. `Q` can ask that "somewhere" be in a good set.
Two slots (`full` true/false, see `Ascend`).
-/
class Attains (S : (ι → K) → K) [Summator S] (full : Bool)
    (Q : outParam ((ι → Prop) → Prop)) : Prop where
  sure {p} : (∀ i, p i) → Q p
  bound {p f} : Q p → Valid S f →
    (mass S = 0 ∧ S f = 0) ∨
    (0 < mass S ∧ ∃ i, p i ∧ S f ≤ mass S * f i)

namespace Attains

variable (S : (ι → K) → K) [Summator S] (full : Bool)
  {Q : (ι → Prop) → Prop} [t : Attains S full Q]
include t
variable {p : ι → Prop} {f g : ι → K}

theorem diff (h : Q p) (hf : Valid S f) (hg : Valid S g) :
    (mass S = 0 ∧ S f - S g = 0) ∨
    (0 < mass S ∧ ∃ i, p i ∧ S f - S g ≤ mass S * (f i - g i)) := by
  have k := Sums.sub S (Sums.self S f hf) (Sums.self S g hg)
  rw [← k.eq]
  exact t.bound h k.valid

variable [IsStrictOrderedRing K]

theorem le (h : Q p) (hf : Valid S f) (hg : Valid S g) (r : ∀ i, p i → f i ≤ g i) :
    S f ≤ S g := by
  rcases diff S full h hf hg with k | ⟨e,i,hi,k⟩
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     have q2 := Tropic.Op.leSub ({ K := K, field := qi1, order := qi2, strict := qi4 }) (S f) (S g)
     have q3 := Tropic.Step.of_zero ({ K := K, field := qi1, order := qi2, strict := qi4 }) (Tropic.Op.sub { K := K, field := qi1, order := qi2, strict := qi4 } (S f) (S g)) true (And.right k)
     have q4 := @Iff.mpr _ (Tropic.Good { K := K, field := qi1, order := qi2, strict := qi4 } true true (Tropic.Op.sub { K := K, field := qi1, order := qi2, strict := qi4 } (S f) (S g))) q2 q3
     exact Classical.byContradiction (fun (q1 : ¬S f ≤ S g) => q1 q4))
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     let q3 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi4 }
     have q4 := Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (mass S)
     have q6 := fun (q2 : ¬Tropic.Good q3 true false (mass S)) => @Iff.mp (0 < mass S) (¬Tropic.Good q3 true true (mass S)) q4 e (Tropic.Step.sign_cover _ _ q2)
     have q7 := @Iff.mp _ (Tropic.Good q3 true true (f i - g i)) (Tropic.Op.leSub q3 (f i) (g i)) (r _ hi)
     have q8 := Tropic.Step.prod_sign q3 (mass S) (f i - g i) (mass S * (f i - g i)) rfl false true (Classical.byContradiction q6) q7
     let q9 := Tropic.Op.sub q3 (S f) (S g)
     have q10 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q9 (mass S * (f i - g i))) (Tropic.fork q3 1 (fun h => mass S * (f i - g i)) fun h => q9) }) 1 (mass S * (f i - g i)) 7 rfl rfl
     have q11 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q9 (mass S * (f i - g i))) (Tropic.fork q3 1 (fun h => mass S * (f i - g i)) fun h => q9) }) 0 (Tropic.Op.sub q3 q9
       (mass S * (f i - g i))) 7 rfl rfl
     have q12 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 q9 (mass S * (f i - g i)))) (Tropic.Op.leSub q3 q9 (mass S * (f i - g i))) k
     have q13 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Lin.ofGood _ _ _ q9 true _ _ q10 q8) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q11 q12)
     have q14 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero _ _ _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q13
     have q18 := fun (q1 : ¬S f ≤ S g) => have q16 := (fun (q15 : Tropic.Good q3 true true q9) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _) q15) :);
       (Tropic.Lin.finish q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q9 (mass S * (f i - g i))) (Tropic.fork q3 1 (fun h => mass S * (f i - g i)) fun h => q9) }) true q9 true (Tropic.Pack.spot (Nat.pow 7 2))
          (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) q14 0 (@Tropic.checked q3 _ _ 7 rfl rfl) q16 :)
     exact Classical.byContradiction q18)

instance (priority := low) : Ascend S (· ≤ ·) full where
  Along := Q
  surely := t.sure
  lift _ {_ _} hf hg h := le S full h hf hg fun _ e => e

instance (priority := low) : Ascend S Eq full where
  Along := Q
  surely := t.sure
  lift _ {_ _} hf hg h := (le S full h hf hg fun _ e => e.le).antisymm
    (le S full h hg hf fun _ e => e.ge)

instance (priority := low) {m} [d : Display S m] : Ascend S (· < ·) full where
  Side := 0 < m
  Along := Q
  surely := t.sure
  lift pos {f g} hf hg h := by
    rw [d.eq_mass] at pos
    rcases diff S full h hf hg with k | ⟨e,i,hi,k⟩
    · exact (pos.ne' k.1).elim
    · (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 qi3 _ _ qi4
       let q2 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi4 }
       let q3 := mass S
       let q4 := f i - g i
       let q5 := q3 * q4
       let q6 := Tropic.Op.sub q2 (g i) (f i)
       let q7 : (Tropic.Basis q2) := { base := 13, env := Tropic.fork q2 4 (Tropic.fork q2 1 (Tropic.fork q2 0 (fun h => Tropic.Op.sub q2 (S g) (S f)) fun h => S f) (Tropic.fork q2 2 (fun h => S g) (Tropic.fork q2 3 (fun h => S f - S g)
                                         fun h => Tropic.Op.sub q2 (S f - S g) q5))) (Tropic.fork q2 6 (Tropic.fork q2 5 (fun h => q5) fun h => q4) (Tropic.fork q2 7 (fun h => g i) (Tropic.fork q2 8 (fun h => f i) fun h => q6))) }
       have q8 := Tropic.spot_intro q2 q7 0 (Tropic.Op.sub q2 (S g) (S f)) 13 rfl rfl
       have q9 := Tropic.Lin.radd _ _ _ _ q8 _ _ (Tropic.spot_intro q2 q7 1 (S f) 13 rfl rfl) _ _ (Tropic.spot_intro q2 q7 2 (S g) 13 rfl rfl) (Tropic.Op.subRow q2 (S g) (S f))
       have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q2 q7 3 (S f - S g) 13 rfl rfl) _ _ (Tropic.spot_intro q2 q7 2 (S g) 13 rfl rfl) _ _ (Tropic.spot_intro q2 q7 1 (S f) 13 rfl rfl) (Tropic.Op.subRow q2 (S f) (S g))
       have q11 := Tropic.Lin.rzPlus _ _ _ q10 _ (@Tropic.Lin.radd q2 q7 _ _ (@Tropic.spot_intro q2 q7 4 _ 13 rfl rfl) q5 _ (@Tropic.spot_intro q2 q7 5 q5 13 rfl rfl) _ _ (Tropic.spot_intro q2 q7 3 (S f - S g) 13 rfl rfl)
         (@Tropic.Op.subRow q2 _ q5))
       have q12 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q9 _ q11)
       have q17 := Tropic.spot_intro q2 q7 4 (Tropic.Op.sub q2 (S f - S g) q5) 13 rfl rfl
       have q18 := @Iff.mp _ (Tropic.Good q2 true true (Tropic.Op.sub q2 (S f - S g) q5)) (Tropic.Op.leSub q2 (S f - S g) q5) k
       have q23 := fun (q21 : Tropic.Good q2 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q2 true true q3) (Tropic.Op.ltNot q2 (Tropic.Step.zero q2) q3) e (Tropic.Step.of_zero q2 q3 true q21)
       have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q2 q7 _ (@Tropic.Lin.radd q2 q7 q4 _ (@Tropic.spot_intro q2 q7 6 q4 13 rfl rfl) _ _ (@Tropic.spot_intro q2 q7 7 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q2 q7 8 _ 13 rfl rfl)
         (@Tropic.Op.subRow q2 _ _))) _ (@Tropic.Lin.rzNeg q2 q7 _ (@Tropic.Lin.radd q2 q7 q6 _ (Tropic.spot_intro q2 q7 9 q6 13 rfl rfl) _ _ (@Tropic.spot_intro q2 q7 8 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q2 q7 7 _ 13 rfl rfl)
         (@Tropic.Op.subRow q2 _ _)))
       have q30 := fun (q28 : Tropic.Good q2 true true q6) => Iff.mp (Tropic.Op.ltNot q2 (f i) (g i)) hi (@Iff.mpr _ _ (@Tropic.Op.leSub q2 _ _) q28)
       have q32 := fun (q24 : ¬Tropic.Promo q2 false q6 q4) => have q26 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q2 q7 6 q4 13 rfl rfl) q24 :); have q27 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q25)
         (Tropic.Pack.spot (Nat.pow 13 6)) q26 :); (Tropic.Lin.finish q2 q7 true q6 true (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.spot_intro q2 q7 9 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))))) (Tropic.Pack.spot (Nat.pow 13 6))) q27 0
                                                      (@Tropic.checked q2 q7 _ 13 rfl rfl) q30 :)
       have q33 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q32)
       have q36 := fun (q34 : Tropic.Good q2 false false q6) => have q35 := (@Iff.mpr _ (Tropic.Good q2 true true q6) (Tropic.Op.leSub q2 (g i) (f i)) (Tropic.Step.of_zero _ _ true q34) :); (Iff.mp (Tropic.Op.ltNot q2 (f i) (g i)) hi q35 :)
       have q37 := Tropic.Step.cmp_link _ (Tropic.Step.two q2) _ _ q33 q36
       have q40 := fun (q38 : ¬Tropic.Good q2 true false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q2 true true q3) (Tropic.Op.ltNot q2 (Tropic.Step.zero q2) q3) e (Tropic.Step.sign_cover _ _ q38)
       have q41 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q32)
       have q42 := Tropic.Step.prod_sign q2 q3 q4 q5 rfl false true (Classical.byContradiction q40) (Tropic.Step.sign_cover _ _ q41)
       have q44 := fun (q20 : Tropic.Good q2 true false q5) => Tropic.Step.prod_nz q2 q3 q4 q5 rfl q23 q37 (Tropic.Step.sign_zero _ _ q20 q42)
       have q46 := fun (q1 : ¬S f < S g) => have q15 := (fun (q13 : ¬Tropic.Op.le q2 (S g) (S f)) => q1 (Iff.mpr (Tropic.Op.ltNot q2 (S f) (S g)) q13) :); have q16 := (@Iff.mp _ (Tropic.Good q2 true true (Tropic.Op.sub q2 (S g) (S f)))
         (Tropic.Op.leSub q2 (S g) (S f)) (Classical.byContradiction q15) :); have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q8 q16) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q17 q18) :); (Tropic.Lin.finish q2 q7 true q5 false (Tropic.Pack.spot (Nat.pow 13 5)) (@Tropic.spot_intro _ _ 5 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2)))
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot
                                                                                              (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q19) 0 (@Tropic.checked q2 q7 _ 13 rfl rfl) q44 :)
       exact Classical.byContradiction q46)

theorem ale {s} (h : Q p) (hf : Valid S f) (hg : Valid S g)
    (small : mass S ≼ₐ[s] 1) (r : ∀ i, p i → f i ≤ₐ[s] g i) :
    S f ≤ₐ[s] S g := by
  rcases diff S full h hf hg with k | ⟨e,i,hi,k⟩
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     let q2 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi4 }
     let q3 := max (S f - S g) 0
     let q4 := Tropic.Op.sub q2 q3 (Tropic.Step.zero q2)
     let q5 : (Tropic.Basis q2) := { base := 11, env := Tropic.fork q2 1 (Tropic.fork q2 0 (fun h => Tropic.Op.sub q2 q3 (S f - S g)) fun h => S f - S g) (Tropic.fork q2 2 (fun h => q3) (Tropic.fork q2 3 (fun h => q4) fun h =>
       Tropic.Step.zero q2)) }
     have q6 := Tropic.spot_intro q2 q5 0 (Tropic.Op.sub q2 q3 (S f - S g)) 11 rfl rfl
     have q7 := Tropic.Lin.radd _ _ _ _ q6 _ _ (Tropic.spot_intro q2 q5 1 (S f - S g) 11 rfl rfl) _ _ (Tropic.spot_intro q2 q5 2 q3 11 rfl rfl) (Tropic.Op.subRow q2 q3 (S f - S g))
     have q8 := Tropic.spot_intro q2 q5 4 (Tropic.Step.zero q2) 11 rfl rfl
     have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q2 q5 3 q4 11 rfl rfl) _ _ q8 _ _ (Tropic.spot_intro q2 q5 2 q3 11 rfl rfl) (Tropic.Op.subRow q2 q3 (Tropic.Step.zero q2))
     have q10 := Tropic.Lin.rzPlus _ _ _ q7 _ (Tropic.Lin.rzNeg _ _ _ q9)
     have q11 := Tropic.Step.of_zero _ _ false (@Eq.refl K (Tropic.Step.zero q2))
     have q12 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q10) (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q8 q11)
     have q13 := Tropic.Step.of_zero q2 (S f - S g) true (And.right k)
     have q14 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q2 q5 1 (S f - S g) 11 rfl rfl) q13
     have q21 := fun (q19 : Tropic.Good q2 false false (Tropic.Step.one q2)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q19)
     have q26 := Tropic.checked q2 q5 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1))) 11 rfl rfl
     have q34 := Tropic.Op.maxY q2 (S f - S g) (Tropic.Step.zero q2)
     have q38 := fun (q1 : ¬AlmostLE s (S f) (S g)) => have q18 := (fun (q17 : ¬Tropic.Cmp q2 s (Tropic.Step.one q2) q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q17) :); have q22 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q18) q21 :); have q28 := (fun (q16 : ¬Tropic.Cmp q2 (Tropic.Step.two q2) q3 q4) => have q23 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q2 q5 3 q4 11 rfl rfl) q16 :);
       have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Lin.ofGood _ _ false q3 false _ _ q8 rfl) (Tropic.Pack.spot (Nat.pow 11 3)) q23 :); have q25 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q2 q5 _ q3 _ (Tropic.Lin.rzNeg _ _ _ q9)) _ q24 :); (Tropic.Lin.finish q2 q5 false q3 false (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q2 q5 2 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot
       (Nat.pow 11 3)))) q25 0 q26 q22 :) :); have q30 := (fun (q15 : ¬Tropic.Good q2 false false (Tropic.Op.sub q2 q3 (S f - S g))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q22 (Tropic.Op.maxComp _ _
       (Tropic.Step.zero q2) q15) :); have q31 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q30) :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q14 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q6 q31) :); have q36 := (fun (q33 : Tropic.Good q2 true true q4) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q22
       (Tropic.Step.sign_zero _ q4 q34 q33) :); (Tropic.Lin.finish q2 q5 true q4 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4)))
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q32) 0
                                                   (@Tropic.checked q2 q5 _ 11 rfl rfl) q36 :)
     exact Classical.byContradiction q38)
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     let q2 : Tropic.Kit := { K := K, field := qi1, order := qi2, strict := qi4 }
     let q3 := f i - g i
     have q4 := @Iff.mp _ (¬Tropic.Cmp q2 s (Tropic.Step.one q2) (max q3 0)) (@Iff.refl _) (r _ hi)
     let q6 := max (S f - S g) 0
     let q7 := mass S
     let q8 := q7 * q3
     let q9 := Tropic.Op.sub q2 q6 (Tropic.Step.zero q2)
     let q10 : (Tropic.Basis q2) := { base := 17, env := Tropic.fork q2 5 (Tropic.fork q2 2 (Tropic.fork q2 0 (fun h => max q3 0) (Tropic.fork q2 1 (fun h => Tropic.Step.one q2) fun h => q6)) (Tropic.fork q2 3 (fun h => q7)
                                        (Tropic.fork q2 4 (fun h => q3) fun h => q8))) (Tropic.fork q2 8 (Tropic.fork q2 6 (fun h => q9) (Tropic.fork q2 7 (fun h => Tropic.Op.sub q2 (max q3 0) q3) fun h => Tropic.Op.sub q2 q6 (S f - S g)))
       (Tropic.fork q2 9 (fun h => S f - S g) (Tropic.fork q2 10 (fun h => Tropic.Step.zero q2) fun h => Tropic.Op.sub q2 (S f - S g) q8))) }
     have q11 := Tropic.spot_intro q2 q10 7 (Tropic.Op.sub q2 (max q3 0) q3) 17 rfl rfl
     have q12 := Tropic.Lin.radd _ _ _ _ q11 _ _ (Tropic.spot_intro q2 q10 4 q3 17 rfl rfl) _ _ (Tropic.spot_intro q2 q10 0 (max q3 0) 17 rfl rfl) (Tropic.Op.subRow q2 (max q3 0) q3)
     have q13 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q12)
     have q15 := Tropic.Lin.ofGood _ _ true q3 false _ _ q11 (Tropic.Op.maxX q2 q3 (Tropic.Step.zero q2))
     have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q2 q10 _ (@Tropic.Lin.radd q2 q10 q9 _ (Tropic.spot_intro q2 q10 6 q9 17 rfl rfl) _ _ (@Tropic.spot_intro q2 q10 10 _ 17 rfl rfl) q6 _ (@Tropic.spot_intro q2 q10 2 q6 17 rfl rfl)
       (@Tropic.Op.subRow q2 q6 _))) _ (@Tropic.Lin.radd q2 q10 _ _ (@Tropic.spot_intro q2 q10 11 _ 17 rfl rfl) q8 _ (@Tropic.spot_intro q2 q10 5 q8 17 rfl rfl) _ _ (@Tropic.spot_intro q2 q10 9 _ 17 rfl rfl) (@Tropic.Op.subRow q2 _ q8))
     have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q2 q10 _ _ (@Tropic.spot_intro q2 q10 8 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q2 q10 9 _ 17 rfl rfl) q6 _ (@Tropic.spot_intro q2 q10 2 q6 17 rfl rfl)
       (@Tropic.Op.subRow q2 q6 _)) _ q19
     have q21 := Tropic.spot_intro q2 q10 10 (Tropic.Step.zero q2) 17 rfl rfl
     have q22 := Tropic.Step.of_zero _ _ false (@Eq.refl K (Tropic.Step.zero q2))
     have q23 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q20) (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q21 q22)
     have q26 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q2 q10 _ (@Tropic.Lin.radd q2 q10 q9 _ (Tropic.spot_intro q2 q10 6 q9 17 rfl rfl) _ _ q21 q6 _ (Tropic.spot_intro q2 q10 2 q6 17 rfl rfl) (@Tropic.Op.subRow q2 q6 _)))
     have q39 := Tropic.spot_intro q2 q10 11 (Tropic.Op.sub q2 (S f - S g) q8) 17 rfl rfl
     have q40 := @Iff.mp _ (Tropic.Good q2 true true (Tropic.Op.sub q2 (S f - S g) q8)) (Tropic.Op.leSub q2 (S f - S g) q8) k
     have q44 := Tropic.Op.maxY q2 (S f - S g) (Tropic.Step.zero q2)
     have q51 := fun (q49 : ¬Tropic.Good q2 true false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q2 true true q7) (Tropic.Op.ltNot q2 (Tropic.Step.zero q2) q7) e (Tropic.Step.sign_cover _ _ q49)
     have q64 := Tropic.spot_intro q2 q10 1 (Tropic.Step.one q2) 17 rfl rfl
     have q65 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q64)
     have q69 := fun (q67 : Tropic.Good q2 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q2 true true q7) (Tropic.Op.ltNot q2 (Tropic.Step.zero q2) q7) e (Tropic.Step.of_zero q2 q7 true q67)
     have q70 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q2 q10 3 q7 17 rfl rfl) _ _ q64 small q69 (Tropic.Mag.rootMark q2 s)
     have q76 := fun (q1 : ¬AlmostLE s (S f) (S g)) => have q30 := (fun (q29 : ¬Tropic.Cmp q2 s (Tropic.Step.one q2) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30)
       (Tropic.Step.cmp_z _ _ _ _ q4) :); have q33 := (fun (q25 : ¬Tropic.Cmp q2 (Tropic.Step.two q2) q6 q9) => have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q2 q10 6 q9 17 rfl rfl) q25 :);
       have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Lin.ofGood _ _ false q6 false _ _ q21 rfl) (Tropic.Pack.spot (Nat.pow 17 6)) q27 :); (Tropic.Lin.finish q2 q10 false q6 false (Tropic.Pack.spot
       (Nat.pow 17 2)) (Tropic.spot_intro q2 q10 2 q6 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q28) 0 (@Tropic.checked q2 q10 _ 17 rfl rfl) q31 :) :); have q35 := (fun
       (q24 : ¬Tropic.Good q2 false false (Tropic.Op.sub q2 q6 (S f - S g))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q31 (Tropic.Op.maxComp _ _ (Tropic.Step.zero q2) q24) :); have q36 := (Tropic.Step.of_zero _ _ true
       (Classical.byContradiction q35) :); have q37 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q2 q10 8 _ 17 rfl rfl) q36 :); have q46 := (fun (q43 : Tropic.Good q2 true true q9) => Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q33) q31 (Tropic.Step.sign_zero _ q9 q44 q43) :); have q48 := (fun (q18 : ¬Tropic.Promo q2 true q9 q8) => have q38 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q2 q10 5 q8 17 rfl rfl) q18 :);
       have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q39 q40) :); have q42 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) q37 _ q41 :); (Tropic.Lin.finish q2 q10 true q9 true (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.spot_intro q2 q10 6 q9 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.spot
       (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))))) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11)))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q42) 0 (@Tropic.checked q2 q10 _ 17 rfl rfl) q46 :) :); have q54 := (fun (q17 : Tropic.Good q2 true true q3) =>
       have q52 := (Tropic.Step.prod_sign q2 q7 q3 q8 rfl false true (Classical.byContradiction q51) q17 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q48) q52 :) :); have q56 := (fun (q5 : ¬Tropic.Promo q2 true q3
       (max q3 0)) => have q14 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q2 q10 0 (max q3 0) 17 rfl rfl) q5 :); have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q14 (Tropic.Pack.spot
       (Nat.pow 17 7)) q15 :); (Tropic.Lin.finish q2 q10 true q3 true (Tropic.Pack.spot (Nat.pow 17 4)) (@Tropic.spot_intro q2 _ 4 q3 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.spot (Nat.pow 17 7))))
       (Tropic.Lin.plus _ _ _ _ _ q13 _ q16) 0 (@Tropic.checked q2 q10 _ 17 rfl rfl) q54 :) :); have q57 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56) :); have q59 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q48) :); have q60 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q31 :); have q62 := (fun (q58 : Tropic.Good q2 false false q3) => Tropic.Step.cmp_link _ (Tropic.Step.two q2) _ _ q59 q60
       (Tropic.Step.prod_right q2 q7 q3 q8 rfl q58) :); have q63 := (Tropic.Step.cmp_link _ (Tropic.Step.two q2) _ _ q57 q62 :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ q64 _ _ (Tropic.spot_intro q2 q10 2 q6 17 rfl rfl)
       (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q4) (Tropic.Mag.rootMark q2 s) :); have q71 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ s _ q65) _ (Tropic.Mag.plus _ _ _ _ q66 _ q70) :);
       have q72 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q2 q10 2 q6 17 rfl rfl) _ _ (Tropic.spot_intro q2 q10 6 q9 17 rfl rfl) (Classical.byContradiction q33) q31 (Tropic.Mag.twoMark q2 s) :); have q73 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q2 q10 s _ (@Tropic.Mag.ofMul q2 q10 q7 _ (Tropic.spot_intro q2 q10 3 q7 17 rfl rfl) q3 _ (Tropic.spot_intro q2 q10 4 q3 17 rfl rfl) q8 _ (Tropic.spot_intro q2 q10 5 q8 17 rfl rfl) rfl
       (@Tropic.Step.cmp_link q2 _ q9 q8 q59 q60))) _ q72 :); have q74 := (Tropic.Mag.plus _ _ _ _ q73 _ (@Tropic.Mag.plus q2 q10 s _ (@Tropic.Mag.weak q2 q10 s _ q9 _ (Tropic.spot_intro q2 q10 6 q9 17 rfl rfl) q8 _
       (Tropic.spot_intro q2 q10 5 q8 17 rfl rfl) q59 q60 (Tropic.Mag.twoMark q2 s)) _ (@Tropic.Mag.weak q2 q10 s _ q3 _ (Tropic.spot_intro q2 q10 4 q3 17 rfl rfl) _ _ (Tropic.spot_intro q2 q10 0 (max q3 0) 17 rfl rfl) q57 q62
       (Tropic.Mag.twoMark q2 s))) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) q4 q63 _ (Tropic.Mag.plus _ _ _ _ q71 _ q74)
       (@Tropic.checked q2 q10 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :)
     exact Classical.byContradiction q76)

instance (priority := low) (s) {m} [d : Display S m] : Ascend S (AlmostLE s) full where
  Side := m ≼ₐ[s] 1
  Along := Q
  surely := t.sure
  lift small {_ _} hf hg h := ale S full h hf hg (d.eq_mass ▸ small) fun _ e => e

instance (priority := low) (s) {m} [d : Display S m] : Ascend S (AlmostEq s) full where
  Side := m ≼ₐ[s] 1
  Along := Q
  surely := t.sure
  lift small {_ _} hf hg h :=
    (ale S full h hf hg (d.eq_mass ▸ small) fun _ e => e.le).antisymm
    (ale S full h hg hf (d.eq_mass ▸ small) fun _ e => e.symm.le)

end Attains
end OAI.NumberTheory.RankCircuits.Tally
