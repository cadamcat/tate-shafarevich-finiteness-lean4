-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import Mathlib.Data.Rat.Cast.CharZero
public import OAI.NumberTheory.RankCircuits.Trop.Operations
public import Mathlib.Algebra.Field.Subfield.Basic
import OAI.NumberTheory.RankCircuits.Trop.Tactic

/-!
A "grid" is a way of deriving gaps.

* Field grid: a coefficient field at some growth scale, i.e.,
  all nonzero elements are magnitude-equivalent (at that scale).
* Discrete grid: a subring with minimum positive element 1.

For example, in hyperreals we have the hyperintegers,
the standard reals, and representatives of residues.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Tropic.X

open Growth

variable (k : Kit)

def Gap (x : k.K) := (0 < x → 1 ≤ x) ∧ (x < 0 → x ≤ -1)

namespace Gap

theorem pos (x : k.K) (h : Gap k x) (p : ¬ x ≤ 0) : 0 ≤ x - 1 :=
  sub_nonneg.mpr (h.left (lt_of_not_ge p))

theorem neg (x : k.K) (h : Gap k x) (n : ¬ 0 ≤ x) : x + 1 ≤ 0 :=
  by have := h.right (lt_of_not_ge n); (set_option backward.isDefEq.respectTransparency false in
                                        have q2 := Kit.strict k
                                        let q3 : Kit := { K := k.K, field := k.field, order := k.order, strict := q2 }
                                        have q4 := spot_intro q3 ({ base := 13, env := fork q3 2 (fork q3 0 (fun h => x) (fork q3 1 (fun h => Step.one q3) fun h => x + 1)) (fork q3 3 (fun h => -1) (fork q3 4 (fun h => Step.zero q3) fun h =>
                                          Op.sub q3 x (-1))) }) 3 (-1) 13 rfl rfl
                                        have q5 := spot_intro q3 ({ base := 13, env := fork q3 2 (fork q3 0 (fun h => x) (fork q3 1 (fun h => Step.one q3) fun h => x + 1)) (fork q3 3 (fun h => -1) (fork q3 4 (fun h => Step.zero q3) fun h =>
                                          Op.sub q3 x (-1))) }) 1 (Step.one q3) 13 rfl rfl
                                        have q6 := spot_intro q3 ({ base := 13, env := fork q3 2 (fork q3 0 (fun h => x) (fork q3 1 (fun h => Step.one q3) fun h => x + 1)) (fork q3 3 (fun h => -1) (fork q3 4 (fun h => Step.zero q3) fun h =>
                                          Op.sub q3 x (-1))) }) 4 (Step.zero q3) 13 rfl rfl
                                        have q7 := Lin.radd _ _ _ _ q4 _ _ q5 _ _ q6 (Op.negRow q3 (Step.one q3))
                                        have q8 := Lin.radd _ _ _ _ (@spot_intro q3 _ 5 _ 13 rfl rfl) _ _ q4 _ _ (@spot_intro q3 _ 0 x 13 rfl rfl) (Op.subRow q3 x (-1))
                                        have q9 := Lin.rzPlus _ _ _ (@Lin.radd _ _ x _ (@spot_intro _ _ 0 x 13 rfl rfl) _ _ (@spot_intro _ _ 1 _ 13 rfl rfl) _ _ (@spot_intro _ _ 2 _ 13 rfl rfl) rfl) _ (Lin.rzPlus _ _ _
                                          (Lin.rzNeg _ _ _ q7) _ q8)
                                        have q10 := Step.of_zero _ _ true (@Eq.refl k.K (Step.zero q3))
                                        have q11 := spot_intro q3 ({ base := 13, env := fork q3 2 (fork q3 0 (fun h => x) (fork q3 1 (fun h => Step.one q3) fun h => x + 1)) (fork q3 3 (fun h => -1) (fork q3 4 (fun h => Step.zero q3)
                                          fun h => Op.sub q3 x (-1))) }) 5 (Op.sub q3 x (-1)) 13 rfl rfl
                                        have q12 := @Iff.mp _ (Good q3 true true (Op.sub q3 x (-1))) (Op.leSub q3 x (-1)) this
                                        have q13 := Lin.plus _ _ _ _ (Pack.swap (Pack.spot (Nat.pow 13 4))) (Lin.ofGood _ _ _ (x + 1) _ _ _ q6 q10) (Pack.swap (Pack.spot (Nat.pow 13 5))) (Lin.ofGood _ _ _ (x + 1) _ _ _ q11 q12)
                                        have q14 := Lin.plus _ _ _ _ _ (Lin.ofZero _ _ true (x + 1) _ q9) _ q13
                                        have q16 := fun (q1 : ¬x + 1 ≤ 0) => Lin.finish q3 ({ base := 13, env := fork q3 2 (fork q3 0 (fun h => x) (fork q3 1 (fun h => Step.one q3) fun h => x + 1)) (fork q3 3 (fun h => -1) (fork q3 4
                                          (fun h => Step.zero q3) fun h => Op.sub q3 x (-1))) }) true (x + 1) true (Pack.spot (Nat.pow 13 2)) (@spot_intro _ _ 2 _ 13 rfl rfl) (Pack.plus (Pack.plus (Pack.plus (Pack.plus (Pack.spot
                                          (Nat.pow 13 0)) (Pack.spot (Nat.pow 13 1))) (Pack.swap (Pack.spot (Nat.pow 13 2)))) (Pack.plus (Pack.swap (Pack.plus (Pack.plus (Pack.spot (Nat.pow 13 3)) (Pack.spot (Nat.pow 13 1))) (Pack.swap
                                          (Pack.spot (Nat.pow 13 4))))) (Pack.plus (Pack.plus (Pack.spot (Nat.pow 13 5)) (Pack.spot (Nat.pow 13 3))) (Pack.swap (Pack.spot (Nat.pow 13 0)))))) (Pack.plus (Pack.swap (Pack.spot (Nat.pow 13 4)))
                                          (Pack.swap (Pack.spot (Nat.pow 13 5))))) q14 0 (@checked q3 _ _ 13 rfl rfl) q1
                                        exact Classical.byContradiction q16)

theorem lower (x : k.K) (h : Gap k x) (nz : x ≠ 0) : 1 ≼ x := by
  unfold Gap at h; (set_option backward.isDefEq.respectTransparency false in
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    have q3 := Kit.strict k
                    let q4 : Kit := { K := k.K, field := k.field, order := k.order, strict := q3 }
                    let q5 := Step.one q4
                    let q6 := Step.zero q4
                    let q7 := Op.sub q4 q5 x
                    let q8 : (Basis q4) := { base := 11, env := fork q4 2 (fork q4 0 (fun h => -1) (fork q4 1 (fun h => q5) fun h => q6)) (fork q4 3 (fun h => Op.sub q4 x (-1)) (fork q4 4 (fun h => x) fun h => q7)) }
                    have q9 := Lin.radd _ _ _ _ (spot_intro q4 q8 0 (-1) 11 rfl rfl) _ _ (spot_intro q4 q8 1 q5 11 rfl rfl) _ _ (spot_intro q4 q8 2 q6 11 rfl rfl) (Op.negRow q4 q5)
                    have q10 := Lin.radd _ _ _ _ (spot_intro q4 q8 3 (Op.sub q4 x (-1)) 11 rfl rfl) _ _ (spot_intro q4 q8 0 (-1) 11 rfl rfl) _ _ (spot_intro q4 q8 4 x 11 rfl rfl) (Op.subRow q4 x (-1))
                    have q11 := Lin.ofZero _ _ true q5 _ (Lin.rzPlus _ _ _ (Lin.rzNeg _ _ _ q9) _ q10)
                    have q12 := Lin.ofGood _ _ _ q5 _ _ _ (spot_intro q4 q8 2 q6 11 rfl rfl) (Step.of_zero _ _ true (@Eq.refl k.K q6))
                    have q13 := Lin.plus _ _ _ _ _ q11 (Pack.swap (Pack.spot (Nat.pow 11 2))) q12
                    have q38 := fun (q1 : ¬Grow 2 1 x) => have q14 := (Lin.ofSmall _ _ true q5 false _ _ (spot_intro q4 q8 4 x 11 rfl rfl) q1 :); have q19 := (fun (q18 : Promo q4 true q5 x) => q1 (Step.promo_cmp _ _ _ _ q18) :);
                      have q20 := (Lin.ofNotPromo _ _ _ _ _ _ (spot_intro q4 q8 4 x 11 rfl rfl) q19 :); have q25 := (fun (q17 : ¬Promo q4 true q5 q7) => have q21 := (Lin.ofNotPromo _ _ _ _ _ _ (spot_intro q4 q8 5 q7 11 rfl rfl) q17 :);
                      have q22 := (Lin.plus _ _ _ _ (Pack.swap (Pack.spot (Nat.pow 11 4))) q20 (Pack.swap (Pack.spot (Nat.pow 11 5))) q21 :); have q23 := (Lin.plus _ _ _ _ _ (@Lin.ofZero q4 q8 _ q5 _ (@Lin.radd q4 q8 q7 _
                      (@spot_intro q4 q8 5 q7 11 rfl rfl) x _ (spot_intro q4 q8 4 x 11 rfl rfl) q5 _ (spot_intro q4 q8 1 q5 11 rfl rfl) (@Op.subRow q4 q5 x))) _ q22 :); (Lin.finish q4 q8 true q5 true (Pack.spot (Nat.pow 11 1))
                      (spot_intro q4 q8 1 q5 11 rfl rfl) (Pack.plus (Pack.plus (Pack.plus (Pack.spot (Nat.pow 11 5)) (Pack.spot (Nat.pow 11 4))) (Pack.swap (Pack.spot (Nat.pow 11 1)))) (Pack.plus (Pack.swap (Pack.spot (Nat.pow 11 4)))
                      (Pack.swap (Pack.spot (Nat.pow 11 5))))) q23 0 (@checked q4 q8 _ 11 rfl rfl) (Step.pos_one q4) :) :); have q29 := (fun (q16 : ¬Good q4 true true x) => have q26 := (@Iff.mpr (0 < x) (¬Good q4 true true x)
                      (Op.ltNot q4 q6 x) q16 :); have q27 := (@Iff.mp (1 ≤ x) (Good q4 true true q7) (Op.leSub q4 q5 x) (Op.impApp _ _ (And.left h) q26) :); (Step.promo_sign _ _ _ _ (Classical.byContradiction q25) q27 :) :);
                      have q32 := (fun (q15 : Good q4 true false x) => have q30 := (Step.sign_zero _ _ q15 (Classical.byContradiction q29) :); (@Iff.mp _ (¬Good q4 false false x) (Iff.refl (¬x = 0)) nz q30 :) :); have q33 := (@Iff.mpr
                      (x < 0) (¬Good q4 true false x) (Op.ltNot q4 x q6) q32 :); have q34 := (@Iff.mp _ (Good q4 true true (Op.sub q4 x (-1))) (Op.leSub q4 x (-1)) (Op.impApp _ _ (And.right h) q33) :); have q35 := (Lin.ofGood _ _ _ q5 _ _ _
                      (spot_intro q4 q8 3 (Op.sub q4 x (-1)) 11 rfl rfl) q34 :); have q36 := (Lin.plus _ _ _ _ (Pack.spot (Nat.pow 11 4)) q14 (Pack.swap (Pack.spot (Nat.pow 11 3))) q35 :);
                      (Lin.finish q4 q8 true q5 true (Pack.spot (Nat.pow 11 1)) (@spot_intro _ _ 1 _ 11 rfl rfl) (Pack.plus (Pack.plus (Pack.plus (Pack.swap (Pack.plus (Pack.plus (Pack.spot (Nat.pow 11 0)) (Pack.spot (Nat.pow 11 1)))
                         (Pack.swap (Pack.spot (Nat.pow 11 2))))) (Pack.plus (Pack.plus (Pack.spot (Nat.pow 11 3)) (Pack.spot (Nat.pow 11 0))) (Pack.swap (Pack.spot (Nat.pow 11 4))))) (Pack.swap (Pack.spot (Nat.pow 11 2)))) (Pack.plus
                         (Pack.spot (Nat.pow 11 4)) (Pack.swap (Pack.spot (Nat.pow 11 3))))) (Lin.plus _ _ _ _ _ q13 _ q36) 0 (@checked q4 q8 _ 11 rfl rfl) (Step.pos_one q4) :)
                    exact Classical.byContradiction q38)

end Gap

structure Grid where
  scalar : Bool
  ring : Subring k.K
  g : k.K
  unit : scalar = true → ∀ x ∈ ring, x ≼ₐ[g] 1
  inv : scalar = true → ∀ x ∈ ring, x⁻¹ ∈ ring
  discrete : scalar = false → ∀ x ∈ ring, Gap k x


namespace G

variable (r : Grid k)

def Mem (x : k.K) := x ∈ r.ring

theorem upper (x : k.K) (hx : Mem k r x) (h : r.scalar = true) :
    x ≼ₐ[r.g] 1 := r.unit h x hx

theorem gap (x : k.K) (hx : Mem k r x) (h : r.scalar = false) :
    Gap k x := r.discrete h x hx

theorem lower (x : k.K) (hx : Mem k r x) (h : r.scalar = true) (nz : x ≠ 0) :
    1 ≼ₐ[r.g] x := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := Kit.strict k
   let q3 : Kit := { K := k.K, field := k.field, order := k.order, strict := q2 }
   have q4 := @Iff.mp _ (¬Good q3 false false x) (Iff.refl (¬x = 0)) nz
   have q5 := spot_intro q3 ({ base := 9, env := fork q3 0 (fun h => x) (fork q3 1 (fun h => Step.one q3) fun h => x⁻¹) }) 1 (Step.one q3) 9 rfl rfl
   have q6 := Mag.ofUnit _ _ r.g _ (Mag.negUnit _ _ _ (Mag.ofOne _ _ _ q5))
   have q9 := fun (q7 : Good q3 false false x⁻¹) => @Iff.mp _ (¬Good q3 false false x) (Iff.refl (¬x = 0)) nz (@Iff.mp _ _ (@Step.inv_good q3 x _ rfl _ _) q7)
   have q10 := Mag.weak _ _ _ _ _ _ (@spot_intro q3 _ 2 _ 9 rfl rfl) _ _ q5 (Grid.unit _ h _ (Grid.inv _ h _ hx)) q9 (Mag.rootMark q3 r.g)
   have q11 := Mag.plus _ _ _ _ (@Mag.ofUnit q3 _ _ _ (@Mag.ofInv q3 _ x _ (@spot_intro q3 _ 0 x 9 rfl rfl) _ _ (@spot_intro q3 _ 2 _ 9 rfl rfl) rfl q4)) _ q10
   have q12 := spot_intro q3 ({ base := 9, env := fork q3 0 (fun h => x) (fork q3 1 (fun h => Step.one q3) fun h => x⁻¹) }) 0 x 9 rfl rfl
   have q13 := checked q3 ({ base := 9, env := fork q3 0 (fun h => x) (fork q3 1 (fun h => Step.one q3) fun h => x⁻¹) }) (Pack.plus (Pack.plus (Pack.spot (Nat.pow 9 1)) (Pack.swap (Pack.spot (Nat.pow 9 0)))) (Pack.plus (Pack.times
     (Pack.swap (Pack.spot (Nat.pow 9 1))) 2) (Pack.plus (Pack.plus (Pack.spot (Nat.pow 9 0)) (Pack.spot (Nat.pow 9 2))) (Pack.plus (Pack.spot (Nat.pow 9 1)) (Pack.swap (Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
   have q15 := fun (q1 : ¬Grow r.g 1 x) => have q14 := (Mag.forceOut _ _ _ _ _ _ q12 _ _ q5 q1 q4 _ (Mag.plus _ _ _ _ (Mag.times _ _ _ _ q6 2) _ q11) q13 :); (Mag.finish _ _ q14 :)
   exact Classical.byContradiction q15)

local notation "M" => Mem k r

theorem zero : M 0 := r.ring.zero_mem

theorem one : M 1 := r.ring.one_mem

theorem nat (n : ℕ) : M n := natCast_mem r.ring n

theorem int (n : ℤ) : M n := intCast_mem r.ring n

abbrev integerCast : ℤ → k.K := Int.cast

theorem invert (x y : k.K) (hx : M x) (e : x⁻¹ = y) (s : r.scalar = true) : M y :=
  e ▸ r.inv s x hx

theorem pow (x y : k.K) (n : ℕ) (hx : M x) (e : x^n = y) : M y :=
  e ▸ r.ring.pow_mem hx n

theorem add (x y z : k.K) (hx : M x) (hy : M y) (e : x+y=z) : M z :=
  e ▸ r.ring.add_mem hx hy

theorem sub (x y z : k.K) (hx : M x) (hy : M y) (e : z+y=x) : M z := by
  rw [eq_sub_of_add_eq e]
  exact r.ring.sub_mem hx hy

theorem mul (x y z : k.K) (hx : M x) (hy : M y) (e : x*y=z) : M z :=
  e ▸ r.ring.mul_mem hx hy

theorem hi (x y : k.K) (hx : M x) (hy : M y) : M (max x y) :=
  (max_choice x y).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)

theorem lo (x y : k.K) (hx : M x) (hy : M y) : M (min x y) :=
  (min_choice x y).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)

theorem abs' (x : k.K) (hx : M x) : M |x| :=
  hi k r x (-x) hx (r.ring.neg_mem hx)

theorem multiple (x y : k.K) (m : ℕ) (hx : M x)
    (e : (1:ℕ) • y = m • x) : M y := by
  rw [one_nsmul] at e
  rw [e,nsmul_eq_mul]
  exact r.ring.mul_mem (nat k r m) hx

theorem scale (x y : k.K) (n m : ℕ) (hx : M x)
    (e : (n+1) • y = m • x) (h : r.scalar = true) : M y := by
  rw [nsmul_eq_mul,nsmul_eq_mul] at e
  have hn := (Nat.cast_ne_zero (R:=k.K)).mpr (Nat.succ_ne_zero n)
  rw [← inv_mul_cancel_left₀ hn y, e]
  exact r.ring.mul_mem (r.inv h _ (nat k r _)) (r.ring.mul_mem (nat k r _) hx)

end G

namespace Grid

def lattice (D : Subring k.K) (h : ∀ x ∈ D, Gap k x) : Grid k where
  scalar := false
  ring := D
  g := 2
  unit := by simp
  inv := by simp
  discrete _ := h

def field (F : Subfield k.K) (g : k.K) (h : ∀ x ∈ F, x ≼ₐ[g] 1) : Grid k where
  scalar := true
  ring := F.toSubring
  g := g
  unit _ := h
  inv _ _ hx := F.inv_mem hx
  discrete := by simp

theorem ints (n : ℤ) : Gap k (n:k.K) := by
  constructor
  · intro h
    exact_mod_cast Int.add_one_le_of_lt (Int.cast_pos.mp h)
  · intro h
    have : n < 0 := by exact_mod_cast h
    have : n ≤ -1 := by omega
    exact_mod_cast this

def integral : Grid k :=
  lattice k (Int.castRingHom k.K).range (by rintro _ ⟨n,rfl⟩; exact ints k n)

private theorem tinyNat (n : ℕ) : (n:k.K) ≼ 1 := by
  induction n with
  | zero => rw [Nat.cast_zero]; (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 have q3 := Kit.strict k
                                 let q4 : Kit := { K := k.K, field := k.field, order := k.order, strict := q3 }
                                 have q6 := fun (q1 : @Not (@Grow k.K _ _ 2 0 1)) => Step.cmp_z _ (Step.two q4) (Step.zero q4) (Step.one q4) q1 rfl
                                 exact Classical.byContradiction q6)
  | succ n _ => rw [Nat.cast_succ]; (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1
                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     have q4 := Kit.strict k
                                     let q5 : Kit := { K := k.K, field := k.field, order := k.order, strict := q4 }
                                     let q6 := Step.one q5
                                     have q7 := fun (q3 : Good q5 false false q6) => Step.pos_one _ (Step.of_zero _ _ true q3)
                                     let q9 := Step.two q5
                                     have q10 := spot_intro q5 ({ base := 7, env := fork q5 0 (fun h => q6) (fork q5 1 (fun h => Nat.cast n + 1) fun h => Nat.cast n) }) 2 (Nat.cast n) 7 rfl rfl
                                     have q11 := spot_intro q5 ({ base := 7, env := fork q5 0 (fun h => q6) (fork q5 1 (fun h => Nat.cast n + 1) fun h => Nat.cast n) }) 0 q6 7 rfl rfl
                                     have q12 := spot_intro q5 ({ base := 7, env := fork q5 0 (fun h => q6) (fork q5 1 (fun h => Nat.cast n + 1) fun h => Nat.cast n) }) 1 (Nat.cast n + 1) 7 rfl rfl
                                     have q13 := Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (@Eq.refl k.K (Nat.cast n + 1))
                                     have q14 := Lin.ofZero _ _ false (Nat.cast n + 1) _ (Lin.rzNeg _ _ _ q13)
                                     have q21 := checked q5 ({ base := 7, env := fork q5 0 (fun h => q6) (fork q5 1 (fun h => Nat.cast n + 1) fun h => Nat.cast n) }) (Pack.plus (Pack.plus (Pack.spot (Nat.pow 7 1)) (Pack.swap (Pack.spot
                                       (Nat.pow 7 0)))) (Pack.plus (Pack.plus (Pack.spot (Nat.pow 7 0)) (Pack.swap (Pack.spot (Nat.pow 7 2)))) (Pack.plus (Pack.spot (Nat.pow 7 2)) (Pack.swap (Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                     have q23 := fun (q1 : @Not (@Grow k.K _ _ 2 (Nat.cast n + 1) 1)) => have q17 := (fun (q8 : ¬Cmp q5 q9 (Nat.cast n + 1) (Nat.cast n)) => have q15 := (Lin.plus _ _ _ _ (Pack.spot (Nat.pow 7 0))
                                       (Lin.ofSmall _ _ false _ false _ _ q11 q1) (Pack.spot (Nat.pow 7 2)) (Lin.ofSmall _ _ false _ false _ _ q10 q8) :); (Lin.finish _ _ _ _ false _ (@spot_intro q5 _ 1 _ 7 rfl rfl) _
                                       (Lin.plus _ _ _ _ _ q14 _ q15) 0 (@checked q5 _ _ 7 rfl rfl) (Step.cmp_z _ q9 _ q6 q1) :) :); have q18 := (Step.cmp_link _ _ _ _ (Classical.byContradiction q17) (Step.cmp_z _ q9 _ q6 q1) :);
                                       have q19 := (Mag.weak _ _ _ q9 _ _ q10 _ _ q11 qi1 q18 (Mag.rootMark q5 q9) :); have q20 := (Mag.plus _ _ _ _ q19 _ (@Mag.weak q5 _ q9 q9 _ _ q12 _ _ q10 (Classical.byContradiction q17)
                                       (Step.cmp_z _ q9 _ q6 q1) (Mag.rootMark q5 q9)) :); have q22 := (Mag.forceOut _ _ _ q9 _ _ q11 _ _ q12 q1 q7 _ q20 q21 :); (Mag.finish _ _ q22 :)
                                     exact Classical.byContradiction q23)

private theorem tinyInt (n : ℤ) : (n:k.K) ≼ 1 := by
  cases n with
  | ofNat n => simpa using tinyNat k n
  | negSucc n =>
    rw [Int.cast_negSucc]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 : k.K := -Nat.cast (n + 1)
     have q5 := Kit.strict k
     let q6 : Kit := { K := k.K, field := k.field, order := k.order, strict := q5 }
     let q7 := Step.one q6
     have q8 := fun (q4 : Good q6 false false q7) => Step.pos_one _ (Step.of_zero _ _ true q4)
     let q10 := Step.two q6
     have q11 := spot_intro q6 ({ base := 7, env := fork q6 1 (fork q6 0 (fun h => q7) fun h => q3) (fork q6 2 (fun h => Nat.cast (n + 1)) fun h => Step.zero q6) }) 1 q3 7 rfl rfl
     have q12 := spot_intro q6 ({ base := 7, env := fork q6 1 (fork q6 0 (fun h => q7) fun h => q3) (fork q6 2 (fun h => Nat.cast (n + 1)) fun h => Step.zero q6) }) 2 (Nat.cast (n + 1)) 7 rfl rfl
     have q13 := spot_intro q6 ({ base := 7, env := fork q6 1 (fork q6 0 (fun h => q7) fun h => q3) (fork q6 2 (fun h => Nat.cast (n + 1)) fun h => Step.zero q6) }) 3 (Step.zero q6) 7 rfl rfl
     have q14 := Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (Op.negRow q6 (Nat.cast (n + 1)))
     have q20 := spot_intro q6 ({ base := 7, env := fork q6 1 (fork q6 0 (fun h => q7) fun h => q3) (fork q6 2 (fun h => Nat.cast (n + 1)) fun h => Step.zero q6) }) 0 q7 7 rfl rfl
     have q23 := checked q6 ({ base := 7, env := fork q6 1 (fork q6 0 (fun h => q7) fun h => q3) (fork q6 2 (fun h => Nat.cast (n + 1)) fun h => Step.zero q6) }) (Pack.plus (Pack.plus (Pack.spot (Nat.pow 7 1)) (Pack.swap (Pack.spot
       (Nat.pow 7 0)))) (Pack.plus (Pack.plus (Pack.spot (Nat.pow 7 0)) (Pack.swap (Pack.spot (Nat.pow 7 2)))) (Pack.plus (Pack.spot (Nat.pow 7 2)) (Pack.swap (Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
     have q25 := fun (q1 : ¬Grow 2 q3 1) => have q18 := (fun (q9 : ¬Cmp q6 q10 q3 (Nat.cast (n + 1))) => have q15 := (Lin.plus _ _ _ _ (Pack.swap (Pack.spot (Nat.pow 7 3))) (Lin.ofGood _ _ false q3 true _ _ q13 rfl) (Pack.spot
       (Nat.pow 7 2)) (Lin.ofSmall _ _ false _ false _ _ q12 q9) :); have q16 := (Lin.plus _ _ _ _ _ (Lin.ofZero _ _ false q3 _ (Lin.rzNeg _ _ _ q14)) _ q15 :); (Lin.finish _ _ _ _ true _ (@spot_intro q6 _ 1 q3 7 rfl rfl) _ q16 0
       (@checked q6 _ _ 7 rfl rfl) (Step.cmp_z _ q10 _ q7 q1) :) :); have q19 := (Step.cmp_link _ _ _ _ (Classical.byContradiction q18) (Step.cmp_z _ q10 _ q7 q1) :); have q21 := (Mag.weak _ _ _ q10 _ _ q12 _ _ q20 (tinyNat k (n + 1)) q19
       (Mag.rootMark q6 q10) :); have q22 := (Mag.plus _ _ _ _ q21 _ (@Mag.weak q6 _ q10 q10 q3 _ q11 _ _ q12 (Classical.byContradiction q18) (Step.cmp_z _ q10 _ q7 q1) (Mag.rootMark q6 q10)) :);
       have q24 := (Mag.forceOut _ _ _ q10 _ _ q20 _ _ q11 q1 q8 _ q22 q23 :); (Mag.finish _ _ q24 :)
     exact Classical.byContradiction q25)

def rational : Grid k :=
  field k (Rat.castHom k.K).fieldRange 2 (by
    rintro _ ⟨q,rfl⟩
    change (q:k.K) ≼ 1
    rw [Rat.cast_def]
    have hd : 1 ≤ (q.den:k.K) := by exact_mod_cast q.den_pos
    (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have qq4 := Kit.strict k
     let qq5 : Kit := { K := k.K, field := k.field, order := k.order, strict := qq4 }
     let qq7 : k.K := Step.two qq5
     let qq8 : k.K := Step.one qq5
     have qq11 := Step.inv_good _ _ _ (@Eq.refl k.K (Op.inv qq5 (Nat.cast q.den))) false false
     have qq14 := spot_intro qq5 ({ base := 13, env := fork qq5 2 (fork qq5 0 (fun h => qq8) (fork qq5 1 (fun h => Int.cast q.num / Nat.cast q.den) fun h => Nat.cast q.den)) (fork qq5 3 (fun h => Op.inv qq5 (Nat.cast q.den)) (fork qq5 4
       (fun h => Int.cast q.num) fun h => Op.sub qq5 qq8 (Nat.cast q.den))) }) 2 (Nat.cast q.den) 13 rfl rfl
     have qq15 := spot_intro qq5 ({ base := 13, env := fork qq5 2 (fork qq5 0 (fun h => qq8) (fork qq5 1 (fun h => Int.cast q.num / Nat.cast q.den) fun h => Nat.cast q.den)) (fork qq5 3 (fun h => Op.inv qq5 (Nat.cast q.den)) (fork qq5 4
       (fun h => Int.cast q.num) fun h => Op.sub qq5 qq8 (Nat.cast q.den))) }) 3 (Op.inv qq5 (Nat.cast q.den)) 13 rfl rfl
     have qq19 := spot_intro qq5 ({ base := 13, env := fork qq5 2 (fork qq5 0 (fun h => qq8) (fork qq5 1 (fun h => Int.cast q.num / Nat.cast q.den) fun h => Nat.cast q.den)) (fork qq5 3 (fun h => Op.inv qq5 (Nat.cast q.den)) (fork qq5 4
       (fun h => Int.cast q.num) fun h => Op.sub qq5 qq8 (Nat.cast q.den))) }) 5 (Op.sub qq5 qq8 (Nat.cast q.den)) 13 rfl rfl
     have qq20 := @Iff.mp (@LE.le k.K _ 1 (Nat.cast q.den)) (Good qq5 true true (Op.sub qq5 qq8 (Nat.cast q.den))) (Op.leSub qq5 qq8 (Nat.cast q.den)) hd
     have qq24 := fun (qq18 : ¬Promo qq5 true qq8 (Nat.cast q.den)) => have qq21 := (Lin.plus _ _ _ _ (Pack.swap (Pack.spot (Nat.pow 13 2))) (Lin.ofNotPromo _ _ _ _ _ _ qq14 qq18) (Pack.swap (Pack.spot (Nat.pow 13 5)))
       (Lin.ofGood _ _ _ qq8 _ _ _ qq19 qq20) :); have qq22 := (Lin.plus _ _ _ _ _ (@Lin.ofZero qq5 _ _ qq8 _ (@Lin.radd qq5 _ _ _ (@spot_intro qq5 _ 5 _ 13 rfl rfl) _ _ qq14 qq8 _ (@spot_intro qq5 _ 0 qq8 13 rfl rfl)
       (@Op.subRow qq5 qq8 _))) _ qq21 :); (Lin.finish qq5 ({ base := 13, env := fork qq5 2 (fork qq5 0 (fun h => qq8) (fork qq5 1 (fun h => Int.cast q.num / Nat.cast q.den) fun h => Nat.cast q.den)) (fork qq5 3 (fun h => Op.inv qq5
                                              (Nat.cast q.den)) (fork qq5 4 (fun h => Int.cast q.num) fun h => Op.sub qq5 qq8 (Nat.cast q.den))) }) true qq8 true (Pack.spot (Nat.pow 13 0)) (@spot_intro qq5 _ 0 qq8 13 rfl rfl) (Pack.plus
                                              (Pack.plus (Pack.plus (Pack.spot (Nat.pow 13 5)) (Pack.spot (Nat.pow 13 2))) (Pack.swap (Pack.spot (Nat.pow 13 0)))) (Pack.plus (Pack.swap (Pack.spot (Nat.pow 13 2))) (Pack.swap (Pack.spot
                                              (Nat.pow 13 5))))) qq22 0 (@checked qq5 _ _ 13 rfl rfl) (Step.pos_one qq5) :)
     have qq25 := Step.promo_cmp _ _ _ _ (Classical.byContradiction qq24)
     have qq27 := spot_intro qq5 ({ base := 13, env := fork qq5 2 (fork qq5 0 (fun h => qq8) (fork qq5 1 (fun h => Int.cast q.num / Nat.cast q.den) fun h => Nat.cast q.den)) (fork qq5 3 (fun h => Op.inv qq5 (Nat.cast q.den)) (fork qq5 4
       (fun h => Int.cast q.num) fun h => Op.sub qq5 qq8 (Nat.cast q.den))) }) 4 (Int.cast q.num) 13 rfl rfl
     have qq28 := spot_intro qq5 ({ base := 13, env := fork qq5 2 (fork qq5 0 (fun h => qq8) (fork qq5 1 (fun h => Int.cast q.num / Nat.cast q.den) fun h => Nat.cast q.den)) (fork qq5 3 (fun h => Op.inv qq5 (Nat.cast q.den)) (fork qq5 4
       (fun h => Int.cast q.num) fun h => Op.sub qq5 qq8 (Nat.cast q.den))) }) 0 qq8 13 rfl rfl
     have qq31 := spot_intro qq5 ({ base := 13, env := fork qq5 2 (fork qq5 0 (fun h => qq8) (fork qq5 1 (fun h => Int.cast q.num / Nat.cast q.den) fun h => Nat.cast q.den)) (fork qq5 3 (fun h => Op.inv qq5 (Nat.cast q.den)) (fork qq5 4
       (fun h => Int.cast q.num) fun h => Op.sub qq5 qq8 (Nat.cast q.den))) }) 1 (Int.cast q.num / Nat.cast q.den) 13 rfl rfl
     have qq32 := checked qq5 ({ base := 13, env := fork qq5 2 (fork qq5 0 (fun h => qq8) (fork qq5 1 (fun h => Int.cast q.num / Nat.cast q.den) fun h => Nat.cast q.den)) (fork qq5 3 (fun h => Op.inv qq5 (Nat.cast q.den)) (fork qq5 4
       (fun h => Int.cast q.num) fun h => Op.sub qq5 qq8 (Nat.cast q.den))) }) (Pack.plus (Pack.plus (Pack.spot (Nat.pow 13 1)) (Pack.swap (Pack.spot (Nat.pow 13 0)))) (Pack.plus (Pack.plus (Pack.spot (Nat.pow 13 0)) (Pack.swap (Pack.plus
       (Pack.spot (Nat.pow 13 2)) (Pack.spot (Nat.pow 13 3))))) (Pack.plus (Pack.plus (Pack.plus (Pack.spot (Nat.pow 13 4)) (Pack.spot (Nat.pow 13 3))) (Pack.swap (Pack.spot (Nat.pow 13 1)))) (Pack.plus (Pack.plus (Pack.spot (Nat.pow 13 0))
       (Pack.swap (Pack.spot (Nat.pow 13 4)))) (Pack.plus (Pack.spot (Nat.pow 13 2)) (Pack.swap (Pack.spot (Nat.pow 13 0)))))))) 13 rfl rfl
     have qq34 := fun (qq1 : @Not (@Grow k.K _ _ 2 (Int.cast q.num / Nat.cast q.den) 1)) => have qq9 := (fun (qq3 : Good qq5 false false (Int.cast q.num)) => have qq6 := (Step.prod_left _ _ _ _ (Op.divRow qq5 (Int.cast q.num)
       (Nat.cast q.den)) qq3 :); (Step.cmp_z _ qq7 _ qq8 qq1 qq6 :) :); have qq13 := (fun (qq10 : Good qq5 false false (Nat.cast q.den)) => have qq12 := (Step.prod_right _ _ _ _ (Op.divRow qq5 (Int.cast q.num) (Nat.cast q.den))
       (Iff.mpr qq11 qq10) :); (Step.cmp_z _ qq7 _ qq8 qq1 qq12 :) :); have qq16 := (Mag.ofInv _ _ _ _ qq14 _ _ qq15 (@Eq.refl k.K (Op.inv qq5 (Nat.cast q.den))) qq13 :); have qq17 := (Mag.plus _ _ _ _ (@Mag.ofUnit qq5 _ qq7 _
       (@Mag.ofOne qq5 _ _ (@spot_intro qq5 _ 0 qq8 13 rfl rfl))) _ (Mag.ofUnit _ _ qq7 _ (Mag.negUnit _ _ _ qq16)) :); have qq26 := (Mag.weak _ _ _ qq7 _ _ (@spot_intro qq5 _ 0 qq8 13 rfl rfl) _ _ qq14 qq25 (Step.cmp_link _ qq7 _ qq8
       (tinyInt k q.num) qq9) (Mag.rootMark qq5 qq7) :); have qq29 := (Mag.weak _ _ _ qq7 _ _ qq27 _ _ qq28 (tinyInt k q.num) qq9 (Mag.rootMark qq5 qq7) :); have qq30 := (Mag.plus _ _ _ _ (@Mag.ofUnit qq5 _ qq7 _ (@Mag.ofMul qq5 _ _ _
       (@spot_intro qq5 _ 4 _ 13 rfl rfl) _ _ qq15 _ _ (@spot_intro qq5 _ 1 _ 13 rfl rfl) (Op.divRow qq5 (Int.cast q.num) (Nat.cast q.den)) (@Step.cmp_z qq5 qq7 _ qq8 qq1))) _ (Mag.plus _ _ _ _ qq29 _ qq26) :);
       have qq33 := (Mag.forceOut _ _ _ qq7 _ _ qq28 _ _ qq31 qq1 (Step.cmp_link _ qq7 _ qq8 (tinyInt k q.num) qq9) _ (Mag.plus _ _ _ _ qq17 _ qq30) qq32 :); (Mag.finish _ _ qq33 :)
     exact Classical.byContradiction qq34))

end Grid

end OAI.NumberTheory.RankCircuits.Tropic.X
