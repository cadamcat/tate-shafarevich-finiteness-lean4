-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: bounded-history NSA model. -/
module
public import Mathlib.Data.Rat.Cast.Order
public import OAI.NumberTheory.RankCircuits.NSA.Algebra

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

/-! Hyper casts -/

section
variable {α : Type u}
local notation "K" => Hy α
local notation "X" => Obj.El ℕˢ

@[simp, norm_cast] theorem hnatCast_id (x : X) :
    (hnatCast x : X) = x := by (suffices q0 : ∀ (x : ℕ), Nat.cast x = x from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℕ instNatCastNat x) _ q4 :); have q7 := (Transfer.finish _ _ (Transfer.tr_eq _ _
                                     (hnatCast x) _ _ _ q5 q3) (fun (q6 : ShelfModel.Sample) => q0 (q2 q6)) :); (Transfer.doneBase q1 _ q7 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q8 :)
                                   exact Transfer.doneClose _ _ q10); clear x; intro x); rfl

@[simp] theorem hnatCast_std [NatCast α] (x : ℕ) :
    (hnatCast (std x) : K) = ↑x := by (suffices q0 : Eq.{u + 1} (α := α) (Nat.cast x) (Nat.cast x) from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          rename_i qi1
                                          have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                          have q2 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std x) _ (fun i => x) q1 (@Transfer.tr_std ShelfModel.Stage.first ℕ x)
                                          have q3 := Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 α qi1 (std x)) _ q2
                                          have q4 := @Transfer.tr_std ShelfModel.Stage.first α (Nat.cast x)
                                          have q5 := Transfer.tr_eq _ _ (hnatCast (std x)) _ _ _ q3 q4
                                          exact Transfer.finish _ _ q5 (fun (q6 : ShelfModel.Sample) => q0))); rfl

variable [Semiring α]

/-- Hyper Nat cast as ring hom. -/
abbrev hnatCastHom (α : Type u) [Semiring α] : X →+* Hy α where
  toFun := hnatCast
  map_zero' := by (suffices q0 : (by rename_i qi1; exact (@Eq α (@Nat.cast α _ (@OfNat.ofNat ℕ (nat_lit 0) (@Zero.toOfNat0 ℕ Nat.instSemiring.toAddZeroClass.toZero))) (@OfNat.ofNat α (nat_lit 0)
                                       (@Zero.toOfNat0 α qi1.toAddZeroClass.toZero))) : Prop) from (by
                      rename_i qi1
                      set_option backward.isDefEq.respectTransparency false in
                      have q1 := @hnatCast._proof_1 α qi1.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast 0
                      have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                      have q3 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) q2 (@Transfer.tr_std ShelfModel.Stage.first ℕ 0)
                      have q4 := Transfer.tr_eq _ _ (hnatCast 0) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q1 _ q3) (@Transfer.tr_std ShelfModel.Stage.first α 0)
                      exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); simp
  map_one' := by (suffices q0 : (by rename_i qi1; exact (@Eq α (@Nat.cast α _ (@OfNat.ofNat ℕ (nat_lit 1) (@One.toOfNat1 ℕ Nat.instSemiring.toMonoidWithZero.toMulOneClass.toOne))) (@OfNat.ofNat α (nat_lit 1)
                                      (@One.toOfNat1 α qi1.toMonoidWithZero.toMulOneClass.toOne))) : Prop) from (by
                     rename_i qi1
                     set_option backward.isDefEq.respectTransparency false in
                     have q1 := @hnatCast._proof_1 α qi1.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast 1
                     have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                     have q3 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q2 (@Transfer.tr_std ShelfModel.Stage.first ℕ 1)
                     have q4 := Transfer.tr_eq _ _ (hnatCast 1) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q1 _ q3) (@Transfer.tr_std ShelfModel.Stage.first α 1)
                     exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); simp
  map_add' := by (suffices q0 : ∀ (x : ℕ), ∀ (y : ℕ), @Eq α (@Nat.cast α _ (@HAdd.hAdd ℕ ℕ ℕ (@instHAdd ℕ Nat.instSemiring.toAdd) x y)) (@HAdd.hAdd α α α (@instHAdd α (@AddSemigroup.toAdd α (@AddMonoid.toAddSemigroup α
                    (@AddCommMonoid.toAddMonoid α _)))) (Nat.cast x) (Nat.cast y)) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     have q23 := fun (q1 : Obj.El (fixed ℕ)) (q2 : Reidx ShelfModel.Stage.first) (q3 : ShelfModel.Sample → ℕ) (q4 : Rep q2.stage q1 q3) =>
                       have q15 := (@hnatCast._proof_1 α qi1.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast q1 :); have q21 := (fun (q5 : Obj.El (fixed ℕ)) (q6 : Reidx q2.stage) (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q6.stage q5 q7) =>
                       have q9 := (@hnatCast._proof_1 α qi1.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast (q1 + q5) :); have q10 := (@instAddHy._proof_1 ℕ Nat.instSemiring.toAdd q1 q5 :); have q11 := (Transfer.Prog.models_push _
                       (fun ρ => ℕ) (fixed ℕ) _ q1 _ (fun i => q3 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q4 q6) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ q7 q11 q8 :);
                       have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q1 + q5) _ (fun i => q3 (q6.run i) + q7 i) (@Transfer.Prog.models_empty q6.stage) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q12) :);
                       have q14 := (@instAddHy._proof_1 α qi1.toAdd (hnatCast q1) (hnatCast q5) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (hnatCast q1) _ (fun i => Nat.cast (q3 (q6.run i)))
                       (@Transfer.Prog.models_empty q6.stage) (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q11) :); have q17 := (@hnatCast._proof_1 α qi1.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast q5 :);
                       have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ q7 (@Transfer.Prog.models_empty q6.stage) q8 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (hnatCast q5) _ (fun i =>
                       Nat.cast (q7 i)) q16 (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q18) :); (Transfer.tr_eq _ _ (hnatCast (q1 + q5)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q13) (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q19) :) :);
                       (@Transfer.tr_all q2.stage (fixed ℕ) (fun i => ℕ) (fun (y : Obj.El (fixed ℕ)) => hnatCast (q1 + y) = HAdd.hAdd (α := Hy α) (hnatCast q1) (hnatCast y)) (fun (i : ShelfModel.Sample) (y : ℕ) => Nat.cast
                          (q3 i + y) = HAdd.hAdd (α := α) (Nat.cast (q3 i)) (Nat.cast y)) (@Transfer.tr_std q2.stage Type ℕ) q21 :)
                     have q24 := Transfer.tr_all _ _ (fun (x : Obj.El (fixed ℕ)) => ∀ (y : Obj.El (fixed ℕ)), hnatCast (x + y) = HAdd.hAdd (α := Hy α) (hnatCast x) (hnatCast y)) (fun (i : ShelfModel.Sample) (x : ℕ) => ∀ (y : ℕ), Nat.cast
                       (x + y) = HAdd.hAdd (α := α) (Nat.cast x) (Nat.cast y)) (@Transfer.tr_std ShelfModel.Stage.first Type ℕ) q23
                     exact Transfer.finish _ _ q24 (fun (q25 : ShelfModel.Sample) => q0))); simp
  map_mul' := by (suffices q0 : ∀ (x : ℕ), ∀ (y : ℕ), @Eq α (@Nat.cast α _ (@HMul.hMul ℕ ℕ ℕ (@instHMul ℕ Nat.instSemiring.toMonoidWithZero.toMulOneClass.toMul) x y)) (@HMul.hMul α α α (@instHMul α (@MulOne.toMul α (@MulOneClass.toMulOne α
                    (@Monoid.toMulOneClass α (@MonoidWithZero.toMonoid α _))))) (Nat.cast x) (Nat.cast y)) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     have q23 := fun (q1 : Obj.El (fixed ℕ)) (q2 : Reidx ShelfModel.Stage.first) (q3 : ShelfModel.Sample → ℕ) (q4 : Rep q2.stage q1 q3) =>
                       have q15 := (@hnatCast._proof_1 α qi1.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast q1 :); have q21 := (fun (q5 : Obj.El (fixed ℕ)) (q6 : Reidx q2.stage) (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q6.stage q5 q7) =>
                       have q9 := (@hnatCast._proof_1 α qi1.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast (q1 * q5) :); have q10 := (@instMulHy._proof_1 ℕ Nat.instSemiring.toMonoidWithZero.toMulOneClass.toMul q1 q5 :);
                       have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q1 _ (fun i => q3 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q4 q6) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                       (fixed ℕ) _ q5 _ q7 q11 q8 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q1 * q5) _ (fun i => q3 (q6.run i) * q7 i) (@Transfer.Prog.models_empty q6.stage)
                       (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q12) :); have q14 := (@instMulHy._proof_1 α qi1.toMonoidWithZero.toMulOneClass.toMul (hnatCast q1) (hnatCast q5) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => α)
                       (fixed α) _ (hnatCast q1) _ (fun i => Nat.cast (q3 (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q11) :);
                       have q17 := (@hnatCast._proof_1 α qi1.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast q5 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ q7 (@Transfer.Prog.models_empty q6.stage) q8 :);
                       have q19 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (hnatCast q5) _ (fun i => Nat.cast (q7 i)) q16 (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q18) :); (Transfer.tr_eq _ _ (hnatCast (q1 * q5)) _ _ _
                       (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q13) (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q19) :) :);
                       (@Transfer.tr_all q2.stage (fixed ℕ) (fun i => ℕ) (fun (y : Obj.El (fixed ℕ)) => hnatCast (q1 * y) = HMul.hMul (α := Hy α) (hnatCast q1) (hnatCast y)) (fun (i : ShelfModel.Sample) (y : ℕ) => Nat.cast
                          (q3 i * y) = HMul.hMul (α := α) (Nat.cast (q3 i)) (Nat.cast y)) (@Transfer.tr_std q2.stage Type ℕ) q21 :)
                     have q24 := Transfer.tr_all _ _ (fun (x : Obj.El (fixed ℕ)) => ∀ (y : Obj.El (fixed ℕ)), hnatCast (x * y) = HMul.hMul (α := Hy α) (hnatCast x) (hnatCast y)) (fun (i : ShelfModel.Sample) (x : ℕ) => ∀ (y : ℕ), Nat.cast
                       (x * y) = HMul.hMul (α := α) (Nat.cast x) (Nat.cast y)) (@Transfer.tr_std ShelfModel.Stage.first Type ℕ) q23
                     exact Transfer.finish _ _ q24 (fun (q25 : ShelfModel.Sample) => q0))); simp

@[simp] theorem hnatCastHom_apply (x : X) : hnatCastHom α x = hnatCast x := rfl

@[simp, norm_cast] theorem hnatCast_zero :
    (hnatCast 0 : K) = 0 :=
  map_zero (hnatCastHom α)

@[simp, norm_cast] theorem hnatCast_one :
    (hnatCast 1 : K) = 1 :=
  map_one (hnatCastHom α)

@[simp, norm_cast] theorem hnatCast_natCast (n : ℕ) :
    (hnatCast ↑n : K) = ↑n :=
  map_natCast (hnatCastHom α) _

@[simp, norm_cast] theorem hnatCast_ofNat (n : ℕ) [n.AtLeastTwo] :
    (hnatCast (ofNat(n)) : K) = ofNat(n) :=
  map_ofNat (hnatCastHom α) _

@[norm_cast] theorem hnatCast_add (x y : X) :
    (hnatCast (x+y) : K) = (↑x : K) + ↑y :=
  map_add (hnatCastHom α) _ _

@[norm_cast] theorem hnatCast_mul (x y : X) :
    (hnatCast (x*y) : K) = (↑x : K) * ↑y :=
  map_mul (hnatCastHom α) _ _

@[norm_cast] theorem hnatCast_pow (x : X) (n : ℕ) :
    (hnatCast (x^n) : K) = (↑x : K)^n :=
  map_pow (hnatCastHom α) _ _

@[norm_cast] theorem hnatCast_hpow (x : X) (n : ℕˢ) :
    (hnatCast (x^n) : K) = (↑x : K)^n := by (suffices q0 : ∀ (x n : ℕ), Nat.cast (x ^ n) = HPow.hPow (α := α) (Nat.cast x) n from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1
                                                have q6 := @hnatCast._proof_1 α qi1.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast (x ^ n)
                                                have q11 := @instPowHy._proof_1 α ℕ NPow.toPow (hnatCast x) n
                                                have q12 := @hnatCast._proof_1 α qi1.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast x
                                                have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 x q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q2
                                                  (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (hnatCast x) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1)
                                                  (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q7) :); have q19 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                  (fixed ℕ) _ n _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow x n) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                  (x ^ n) _ (fun i => q2 i ^ q4 i) (@Transfer.Prog.models_empty q1) q9 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q13 q5 :); have q15 := (Transfer.tr_eq _ _
                                                  (hnatCast (x ^ n)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q10) (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q14) :); have q17 := (fun (q16 : ShelfModel.Sample) => q0 (q2 q16) (q4 q16) :);
                                                  (Transfer.doneBase q1 _ (Transfer.finish _ _ q15 q17) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :)
                                                exact Transfer.doneClose _ _ q23); clear x n; intro x n); exact Nat.cast_pow ..

@[simp, norm_cast] theorem hnatCast_inj [CharZero α] {x y : X} :
    (x : K) = ↑y ↔ x = y := by (suffices q0 : ∀ {x y : ℕ}, Eq.{u + 1} (α := α) (Nat.cast x) (Nat.cast y) ↔ x = y from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1 _
                                   have q6 := @hnatCast._proof_1 α qi1.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast x
                                   have q8 := @hnatCast._proof_1 α qi1.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast y
                                   have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 x q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q15 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 y q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ y _ q4
                                     (@Transfer.Prog.models_empty q1) q5 :); have q10 := (Transfer.tr_eq _ _ (hnatCast x) (hnatCast y) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q7) (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q9) :);
                                     have q11 := (Transfer.tr_iff _ _ _ _ q10 (Transfer.tr_eq _ _ _ _ _ _ q3 q5) :); have q13 := (fun (q12 : ShelfModel.Sample) => @q0 (q2 q12) (q4 q12) :); (Transfer.doneBase q1 _
                                     (Transfer.finish _ _ q11 q13) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
                                   exact Transfer.doneClose _ _ q19); clear x y; intro x y); simp

variable [LinearOrder α] [IsStrictOrderedRing α]

theorem hnatCast_strictMono : StrictMono (hnatCast : X → K) := by
  intro x y
  (suffices q0 : ∀ ⦃x7 : ℕ⦄, ∀ ⦃x8 : ℕ⦄, (@LT.lt ℕ Nat.instPreorder.toLT x7 x8) → @LT.lt α _ (Nat.cast x7) (Nat.cast x8) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _
      have q9 := @hnatCast._proof_1 α qi1.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast x
      have q11 := @hnatCast._proof_1 α qi1.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast y
      have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q10 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (hnatCast x) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q6) :); have q18 := (fun
        (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ y _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
        have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ y _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (hnatCast y) _ (fun i => Nat.cast (q4 i)) q10
        (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q12) :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q13 :); have q16 := (fun (q15 : ShelfModel.Sample) => @q0 (q2 q15) (q4 q15) :); have q17 := (Transfer.finish _ _
        (Transfer.tr_arrow _ _ _ _ q8 q14) q16 :); (Transfer.doneBase q1 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :)
      exact Transfer.doneClose _ _ q22); clear x y; intro x y)
  exact Nat.cast_lt.mpr

@[simp, norm_cast] theorem hnatCast_le {x y : X} :
    (x : K) ≤ ↑y ↔ x ≤ y := hnatCast_strictMono.le_iff_le

@[simp, norm_cast] theorem hnatCast_lt {x y : X} :
    (x : K) < ↑y ↔ x < y := hnatCast_strictMono.lt_iff_lt

end

section
variable {α : Type u}
local notation "K" => Hy α
local notation "X" => Obj.El ℤˢ

@[simp, norm_cast] theorem hintCast_id (x : X) :
    (hintCast x : X) = x := by (suffices q0 : ∀ (x : ℤ), Int.cast x = x from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℤ instIntCastInt x) _ q4 :); have q7 := (Transfer.finish _ _ (Transfer.tr_eq _ _
                                     (hintCast x) _ _ _ q5 q3) (fun (q6 : ShelfModel.Sample) => q0 (q2 q6)) :); (Transfer.doneBase q1 _ q7 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q8 :)
                                   exact Transfer.doneClose _ _ q10); clear x; intro x); rfl

@[simp] theorem hintCast_std [IntCast α] (x : ℤ) :
    (hintCast (std x) : K) = ↑x := by (suffices q0 : Eq.{u + 1} (α := α) (Int.cast x) (Int.cast x) from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          rename_i qi1
                                          have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                          have q2 := Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (std x) _ (fun i => x) q1 (@Transfer.tr_std ShelfModel.Stage.first ℤ x)
                                          have q3 := Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 α qi1 (std x)) _ q2
                                          have q4 := @Transfer.tr_std ShelfModel.Stage.first α (Int.cast x)
                                          have q5 := Transfer.tr_eq _ _ (hintCast (std x)) _ _ _ q3 q4
                                          exact Transfer.finish _ _ q5 (fun (q6 : ShelfModel.Sample) => q0))); rfl

variable [Ring α]

/-- Hyper Int cast as ring hom. -/
abbrev hintCastHom (α : Type u) [Ring α] : X →+* Hy α where
  toFun := hintCast
  map_zero' := by (suffices q0 : (by rename_i qi1; exact (@Eq α (@Int.cast α _ (@OfNat.ofNat ℤ (nat_lit 0) (@Zero.toOfNat0 ℤ Int.instSemiring.toAddZeroClass.toZero))) (@OfNat.ofNat α (nat_lit 0)
                                       (@Zero.toOfNat0 α qi1.toAddZeroClass.toZero))) : Prop) from (by
                      rename_i qi1
                      set_option backward.isDefEq.respectTransparency false in
                      have q1 := @hintCast._proof_1 α qi1.toAddGroupWithOne.toIntCast 0
                      have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                      have q3 := Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 0 _ (fun i => 0) q2 (@Transfer.tr_std ShelfModel.Stage.first ℤ 0)
                      have q4 := Transfer.tr_eq _ _ (hintCast 0) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q1 _ q3) (@Transfer.tr_std ShelfModel.Stage.first α 0)
                      exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); simp
  map_one' := by (suffices q0 : (by rename_i qi1; exact (@Eq α (@Int.cast α _ (@OfNat.ofNat ℤ (nat_lit 1) (@One.toOfNat1 ℤ Int.instSemiring.toMonoidWithZero.toMulOneClass.toOne))) (@OfNat.ofNat α (nat_lit 1)
                                      (@One.toOfNat1 α qi1.toMonoidWithZero.toMulOneClass.toOne))) : Prop) from (by
                     rename_i qi1
                     set_option backward.isDefEq.respectTransparency false in
                     have q1 := @hintCast._proof_1 α qi1.toAddGroupWithOne.toIntCast 1
                     have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                     have q3 := Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 1 _ (fun i => 1) q2 (@Transfer.tr_std ShelfModel.Stage.first ℤ 1)
                     have q4 := Transfer.tr_eq _ _ (hintCast 1) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q1 _ q3) (@Transfer.tr_std ShelfModel.Stage.first α 1)
                     exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); simp
  map_add' := by (suffices q0 : ∀ (x : ℤ), ∀ (y : ℤ), @Eq α (@Int.cast α _ (@HAdd.hAdd ℤ ℤ ℤ (@instHAdd ℤ Int.instSemiring.toAdd) x y)) (@HAdd.hAdd α α α (@instHAdd α (@AddSemigroup.toAdd α (@AddMonoid.toAddSemigroup α
                    (@AddCommMonoid.toAddMonoid α _)))) (Int.cast x) (Int.cast y)) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     have q23 := fun (q1 : Obj.El (fixed ℤ)) (q2 : Reidx ShelfModel.Stage.first) (q3 : ShelfModel.Sample → ℤ) (q4 : Rep q2.stage q1 q3) => have q15 := (@hintCast._proof_1 α qi1.toAddGroupWithOne.toIntCast q1 :);
                       have q21 := (fun (q5 : Obj.El (fixed ℤ)) (q6 : Reidx q2.stage) (q7 : ShelfModel.Sample → ℤ) (q8 : Rep q6.stage q5 q7) => have q9 := (@hintCast._proof_1 α qi1.toAddGroupWithOne.toIntCast (q1 + q5) :);
                       have q10 := (@instAddHy._proof_1 ℤ Int.instSemiring.toAdd q1 q5 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q1 _ (fun i => q3 (q6.run i)) (@Transfer.Prog.models_empty q6.stage)
                       (Rep.reidx q4 q6) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q5 _ q7 q11 q8 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (q1 + q5) _ (fun i => q3 (q6.run i) + q7 i)
                       (@Transfer.Prog.models_empty q6.stage) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q12) :); have q14 := (@instAddHy._proof_1 α qi1.toAdd (hintCast q1) (hintCast q5) :); have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                       α) (fixed α) _ (hintCast q1) _ (fun i => Int.cast (q3 (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q11) :);
                       have q17 := (@hintCast._proof_1 α qi1.toAddGroupWithOne.toIntCast q5 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q5 _ q7 (@Transfer.Prog.models_empty q6.stage) q8 :);
                       have q19 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (hintCast q5) _ (fun i => Int.cast (q7 i)) q16 (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q18) :); (Transfer.tr_eq _ _ (hintCast (q1 + q5)) _ _ _
                       (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q13) (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q19) :) :);
                       (@Transfer.tr_all q2.stage (fixed ℤ) (fun i => ℤ) (fun (y : Obj.El (fixed ℤ)) => hintCast (q1 + y) = HAdd.hAdd (α := Hy α) (hintCast q1) (hintCast y)) (fun (i : ShelfModel.Sample) (y : ℤ) => Int.cast
                          (q3 i + y) = HAdd.hAdd (α := α) (Int.cast (q3 i)) (Int.cast y)) (@Transfer.tr_std q2.stage Type ℤ) q21 :)
                     have q24 := Transfer.tr_all _ _ (fun (x : Obj.El (fixed ℤ)) => ∀ (y : Obj.El (fixed ℤ)), hintCast (x + y) = HAdd.hAdd (α := Hy α) (hintCast x) (hintCast y)) (fun (i : ShelfModel.Sample) (x : ℤ) => ∀ (y : ℤ), Int.cast
                       (x + y) = HAdd.hAdd (α := α) (Int.cast x) (Int.cast y)) (@Transfer.tr_std ShelfModel.Stage.first Type ℤ) q23
                     exact Transfer.finish _ _ q24 (fun (q25 : ShelfModel.Sample) => q0))); simp
  map_mul' := by (suffices q0 : ∀ (x : ℤ), ∀ (y : ℤ), @Eq α (@Int.cast α _ (@HMul.hMul ℤ ℤ ℤ (@instHMul ℤ Int.instSemiring.toMonoidWithZero.toMulOneClass.toMul) x y)) (@HMul.hMul α α α (@instHMul α (@MulOne.toMul α (@MulOneClass.toMulOne α
                    (@Monoid.toMulOneClass α (@MonoidWithZero.toMonoid α _))))) (Int.cast x) (Int.cast y)) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     have q23 := fun (q1 : Obj.El (fixed ℤ)) (q2 : Reidx ShelfModel.Stage.first) (q3 : ShelfModel.Sample → ℤ) (q4 : Rep q2.stage q1 q3) => have q15 := (@hintCast._proof_1 α qi1.toAddGroupWithOne.toIntCast q1 :);
                       have q21 := (fun (q5 : Obj.El (fixed ℤ)) (q6 : Reidx q2.stage) (q7 : ShelfModel.Sample → ℤ) (q8 : Rep q6.stage q5 q7) => have q9 := (@hintCast._proof_1 α qi1.toAddGroupWithOne.toIntCast (q1 * q5) :);
                       have q10 := (@instMulHy._proof_1 ℤ Int.instSemiring.toMonoidWithZero.toMulOneClass.toMul q1 q5 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q1 _ (fun i => q3 (q6.run i))
                       (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q4 q6) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q5 _ q7 q11 q8 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _
                       (q1 * q5) _ (fun i => q3 (q6.run i) * q7 i) (@Transfer.Prog.models_empty q6.stage) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q12) :); have q14 := (@instMulHy._proof_1 α qi1.toMonoidWithZero.toMulOneClass.toMul
                       (hintCast q1) (hintCast q5) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (hintCast q1) _ (fun i => Int.cast (q3 (q6.run i))) (@Transfer.Prog.models_empty q6.stage)
                       (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q11) :); have q17 := (@hintCast._proof_1 α qi1.toAddGroupWithOne.toIntCast q5 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q5 _ q7
                       (@Transfer.Prog.models_empty q6.stage) q8 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (hintCast q5) _ (fun i => Int.cast (q7 i)) q16 (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q18) :);
                       (Transfer.tr_eq _ _ (hintCast (q1 * q5)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q13) (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q19) :) :);
                       (@Transfer.tr_all q2.stage (fixed ℤ) (fun i => ℤ) (fun (y : Obj.El (fixed ℤ)) => hintCast (q1 * y) = HMul.hMul (α := Hy α) (hintCast q1) (hintCast y)) (fun (i : ShelfModel.Sample) (y : ℤ) => Int.cast
                          (q3 i * y) = HMul.hMul (α := α) (Int.cast (q3 i)) (Int.cast y)) (@Transfer.tr_std q2.stage Type ℤ) q21 :)
                     have q24 := Transfer.tr_all _ _ (fun (x : Obj.El (fixed ℤ)) => ∀ (y : Obj.El (fixed ℤ)), hintCast (x * y) = HMul.hMul (α := Hy α) (hintCast x) (hintCast y)) (fun (i : ShelfModel.Sample) (x : ℤ) => ∀ (y : ℤ), Int.cast
                       (x * y) = HMul.hMul (α := α) (Int.cast x) (Int.cast y)) (@Transfer.tr_std ShelfModel.Stage.first Type ℤ) q23
                     exact Transfer.finish _ _ q24 (fun (q25 : ShelfModel.Sample) => q0))); simp

@[simp] theorem hintCastHom_apply (x : X) : hintCastHom α x = hintCast x := rfl

@[simp, norm_cast] theorem hintCast_zero :
    (hintCast 0 : K) = 0 :=
  map_zero (hintCastHom α)

@[simp, norm_cast] theorem hintCast_one :
    (hintCast 1 : K) = 1 :=
  map_one (hintCastHom α)

@[simp, norm_cast] theorem hintCast_natCast (n : ℕ) :
    (hintCast ↑n : K) = ↑n :=
  map_natCast (hintCastHom α) _

@[simp, norm_cast] theorem hintCast_ofNat (n : ℕ) [n.AtLeastTwo] :
    (hintCast (ofNat(n)) : K) = ofNat(n) :=
  map_ofNat (hintCastHom α) _

@[simp, norm_cast] theorem hintCast_intCast (n : ℤ) :
    (hintCast ↑n : K) = ↑n :=
  map_intCast (hintCastHom α) _

@[simp, norm_cast] theorem hintCast_hnatCast (x : ℕˢ) :
    (hintCast ↑x : K) = ↑x := by (suffices q0 : ∀ (x : ℕ), Eq.{u + 1} (α := α) (Int.cast (Nat.cast x)) (Nat.cast x) from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1
                                     have q4 := @hintCast._proof_1 α qi1.toAddGroupWithOne.toIntCast (hnatCast x)
                                     have q8 := @hnatCast._proof_1 α qi1.toAddGroupWithOne.toNatCast x
                                     have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q2
                                       (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt x) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _
                                       (hnatCast x) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.tr_eq _ _ (hintCast (hnatCast x)) (hnatCast x) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q7)
                                       (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q5) :); have q11 := (Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0 (q2 q10)) :); (Transfer.doneBase q1 _ q11 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q12 :)
                                     exact Transfer.doneClose _ _ q14); clear x; intro x); simp

@[norm_cast] theorem hintCast_add (x y : X) :
    (hintCast (x+y) : K) = (↑x : K) + ↑y :=
  map_add (hintCastHom α) _ _

@[norm_cast] theorem hintCast_mul (x y : X) :
    (hintCast (x*y) : K) = (↑x : K) * ↑y :=
  map_mul (hintCastHom α) _ _

@[norm_cast] theorem hintCast_sub (x y : X) :
    (hintCast (x-y) : K) = (↑x : K) - ↑y :=
  map_sub (hintCastHom α) _ _

@[simp, norm_cast] theorem hintCast_neg (x : X) :
    (hintCast (-x) : K) = -(↑x : K) :=
  map_neg (hintCastHom α) _

@[norm_cast] theorem hintCast_pow (x : X) (n : ℕ) :
    (hintCast (x^n) : K) = (↑x : K)^n :=
  map_pow (hintCastHom α) _ _

@[norm_cast] theorem hintCast_hpow (x : X) (n : ℕˢ) :
    (hintCast (x^n) : K) = (↑x : K)^n := by (suffices q0 : ∀ (x : ℤ) (n : ℕ), Int.cast (x ^ n) = HPow.hPow (α := α) (Int.cast x) n from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1
                                                have q6 := @hintCast._proof_1 α qi1.toAddGroupWithOne.toIntCast (x ^ n)
                                                have q11 := @instPowHy._proof_1 α ℕ NPow.toPow (hintCast x) n
                                                have q12 := @hintCast._proof_1 α qi1.toAddGroupWithOne.toIntCast x
                                                have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 x q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ q2
                                                  (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (hintCast x) _ (fun i => Int.cast (q2 i)) (@Transfer.Prog.models_empty q1)
                                                  (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q7) :); have q19 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                  (fixed ℕ) _ n _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℤ ℕ NPow.toPow x n) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _
                                                  (x ^ n) _ (fun i => q2 i ^ q4 i) (@Transfer.Prog.models_empty q1) q9 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q13 q5 :); have q15 := (Transfer.tr_eq _ _
                                                  (hintCast (x ^ n)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q10) (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q14) :); have q17 := (fun (q16 : ShelfModel.Sample) => q0 (q2 q16) (q4 q16) :);
                                                  (Transfer.doneBase q1 _ (Transfer.finish _ _ q15 q17) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q21 :)
                                                exact Transfer.doneClose _ _ q23); clear x n; intro x n); exact Int.cast_pow ..

@[simp, norm_cast] theorem hintCast_inj [CharZero α] {x y : X} :
    (x : K) = ↑y ↔ x = y := by (suffices q0 : ∀ {x y : ℤ}, Eq.{u + 1} (α := α) (Int.cast x) (Int.cast y) ↔ x = y from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1 _
                                   have q6 := @hintCast._proof_1 α qi1.toAddGroupWithOne.toIntCast x
                                   have q8 := @hintCast._proof_1 α qi1.toAddGroupWithOne.toIntCast y
                                   have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 x q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q15 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 y q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ y _ q4
                                     (@Transfer.Prog.models_empty q1) q5 :); have q10 := (Transfer.tr_eq _ _ (hintCast x) (hintCast y) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q7) (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q9) :);
                                     have q11 := (Transfer.tr_iff _ _ _ _ q10 (Transfer.tr_eq _ _ _ _ _ _ q3 q5) :); have q13 := (fun (q12 : ShelfModel.Sample) => @q0 (q2 q12) (q4 q12) :); (Transfer.doneBase q1 _
                                     (Transfer.finish _ _ q11 q13) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q17 :)
                                   exact Transfer.doneClose _ _ q19); clear x y; intro x y); simp

variable [LinearOrder α] [IsStrictOrderedRing α]

theorem hintCast_strictMono : StrictMono (hintCast : X → K) := by
  intro x y
  (suffices q0 : ∀ ⦃x7 : ℤ⦄, ∀ ⦃x8 : ℤ⦄, (@LT.lt ℤ instLatticeInt.toSemilatticeInf.toLT x7 x8) → @LT.lt α _ (Int.cast x7) (Int.cast x8) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _
      have q9 := @hintCast._proof_1 α qi1.toAddGroupWithOne.toIntCast x
      have q11 := @hintCast._proof_1 α qi1.toAddGroupWithOne.toIntCast y
      have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q10 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (hintCast x) _ (fun i => Int.cast (q2 i)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q6) :); have q18 := (fun
        (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ y _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
        have q12 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ y _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (hintCast y) _ (fun i => Int.cast (q4 i)) q10
        (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q12) :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q13 :); have q16 := (fun (q15 : ShelfModel.Sample) => @q0 (q2 q15) (q4 q15) :); have q17 := (Transfer.finish _ _
        (Transfer.tr_arrow _ _ _ _ q8 q14) q16 :); (Transfer.doneBase q1 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q20 :)
      exact Transfer.doneClose _ _ q22); clear x y; intro x y)
  exact Int.cast_lt.mpr

@[simp, norm_cast] theorem hintCast_le {x y : X} :
    (x : K) ≤ ↑y ↔ x ≤ y := hintCast_strictMono.le_iff_le

@[simp, norm_cast] theorem hintCast_lt {x y : X} :
    (x : K) < ↑y ↔ x < y := hintCast_strictMono.lt_iff_lt

end

section
variable {α : Type u}
local notation "K" => Hy α
local notation "X" => Obj.El ℚˢ

@[simp, norm_cast] theorem hratCast_id (x : X) :
    (hratCast x : X) = x := by (suffices q0 : ∀ (x : ℚ), Rat.cast x = x from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → ℚ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℚ) (fixed ℚ) _ x _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (@hratCast._proof_1 ℚ instRatCastRat x) _ q4 :); have q7 := (Transfer.finish _ _ (Transfer.tr_eq _ _
                                     (hratCast x) _ _ _ q5 q3) (fun (q6 : ShelfModel.Sample) => q0 (q2 q6)) :); (Transfer.doneBase q1 _ q7 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℚ) q8 :)
                                   exact Transfer.doneClose _ _ q10); clear x; intro x); rfl

@[simp] theorem hratCast_std [RatCast α] (x : ℚ) :
    (hratCast (std x) : K) = ↑x := by (suffices q0 : Eq.{u + 1} (α := α) (Rat.cast x) (Rat.cast x) from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          rename_i qi1
                                          have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                          have q2 := Transfer.Prog.models_push _ (fun ρ => ℚ) (fixed ℚ) _ (std x) _ (fun i => x) q1 (@Transfer.tr_std ShelfModel.Stage.first ℚ x)
                                          have q3 := Transfer.Prog.rep_read _ _ _ _ _ (@hratCast._proof_1 α qi1 (std x)) _ q2
                                          have q4 := @Transfer.tr_std ShelfModel.Stage.first α (Rat.cast x)
                                          have q5 := Transfer.tr_eq _ _ (hratCast (std x)) _ _ _ q3 q4
                                          exact Transfer.finish _ _ q5 (fun (q6 : ShelfModel.Sample) => q0))); rfl

variable [Field α] [CharZero α]

/-- Hyper Rat cast as ring hom. -/
abbrev hratCastHom (α : Type u) [Field α] [CharZero α] : X →+* Hy α where
  toFun := hratCast
  map_zero' := by (suffices q0 : @Eq α (@Rat.cast α _ (@OfNat.ofNat ℚ (nat_lit 0) (@Zero.toOfNat0 ℚ Rat.semiring.toAddZeroClass.toZero))) (@OfNat.ofNat α (nat_lit 0)
                     (@Zero.toOfNat0 α Field.toSemifield.toDivisionSemiring.toAddZeroClass.toZero)) from (by
                      rename_i qi1 _
                      set_option backward.isDefEq.respectTransparency false in
                      have q1 := @hratCast._proof_1 α qi1.toDivisionRing.toRatCast 0
                      have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                      have q3 := Transfer.Prog.models_push _ (fun ρ => ℚ) (fixed ℚ) _ 0 _ (fun i => 0) q2 (@Transfer.tr_std ShelfModel.Stage.first ℚ 0)
                      have q4 := Transfer.tr_eq _ _ (hratCast 0) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q1 _ q3) (@Transfer.tr_std ShelfModel.Stage.first α 0)
                      exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); simp
  map_one' := by (suffices q0 : @Eq α (@Rat.cast α _ (@OfNat.ofNat ℚ (nat_lit 1) (@One.toOfNat1 ℚ Rat.semiring.toMonoidWithZero.toMulOneClass.toOne))) (@OfNat.ofNat α (nat_lit 1)
                    (@One.toOfNat1 α Field.toSemifield.toDivisionSemiring.toMonoidWithZero.toMulOneClass.toOne)) from (by
                     rename_i qi1 _
                     set_option backward.isDefEq.respectTransparency false in
                     have q1 := @hratCast._proof_1 α qi1.toDivisionRing.toRatCast 1
                     have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                     have q3 := Transfer.Prog.models_push _ (fun ρ => ℚ) (fixed ℚ) _ 1 _ (fun i => 1) q2 (@Transfer.tr_std ShelfModel.Stage.first ℚ 1)
                     have q4 := Transfer.tr_eq _ _ (hratCast 1) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q1 _ q3) (@Transfer.tr_std ShelfModel.Stage.first α 1)
                     exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); simp
  map_add' := by (suffices q0 : ∀ (x : ℚ), ∀ (y : ℚ), @Eq α (@Rat.cast α _ (@HAdd.hAdd ℚ ℚ ℚ (@instHAdd ℚ Rat.semiring.toAdd) x y)) (@HAdd.hAdd α α α (@instHAdd α Field.toSemifield.toDivisionSemiring.toAdd) (Rat.cast x) (Rat.cast y)) from
                    (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 _
                     have q23 := fun (q1 : Obj.El (fixed ℚ)) (q2 : Reidx ShelfModel.Stage.first) (q3 : ShelfModel.Sample → ℚ) (q4 : Rep q2.stage q1 q3) => have q15 := (@hratCast._proof_1 α qi1.toDivisionRing.toRatCast q1 :);
                       have q21 := (fun (q5 : Obj.El (fixed ℚ)) (q6 : Reidx q2.stage) (q7 : ShelfModel.Sample → ℚ) (q8 : Rep q6.stage q5 q7) => have q9 := (@hratCast._proof_1 α qi1.toDivisionRing.toRatCast (q1 + q5) :);
                       have q10 := (Transfer.Prog.models_push _ (fun ρ => ℚ) (fixed ℚ) _ q1 _ (fun i => q3 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q4 q6) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℚ)
                       (fixed ℚ) _ q5 _ q7 q10 q8 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℚ Rat.semiring.toAdd q1 q5) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℚ) (fixed ℚ) _ (q1 + q5) _
                       (fun i => q3 (q6.run i) + q7 i) (@Transfer.Prog.models_empty q6.stage) q12 :); have q14 := (@instAddHy._proof_1 α Field.toSemifield.toDivisionSemiring.toAdd (hratCast q1) (hratCast q5) :);
                       have q16 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (hratCast q1) _ (fun i => Rat.cast (q3 (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q10) :);
                       have q17 := (@hratCast._proof_1 α qi1.toDivisionRing.toRatCast q5 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℚ) (fixed ℚ) _ q5 _ q7 (@Transfer.Prog.models_empty q6.stage) q8 :);
                       have q19 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (hratCast q5) _ (fun i => Rat.cast (q7 i)) q16 (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q18) :); (Transfer.tr_eq _ _ (hratCast (q1 + q5)) _ _ _
                       (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q13) (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q19) :) :);
                       (@Transfer.tr_all q2.stage (fixed ℚ) (fun i => ℚ) (fun (y : Obj.El (fixed ℚ)) => hratCast (q1 + y) = HAdd.hAdd (α := Hy α) (hratCast q1) (hratCast y)) (fun (i : ShelfModel.Sample) (y : ℚ) => Rat.cast
                          (q3 i + y) = HAdd.hAdd (α := α) (Rat.cast (q3 i)) (Rat.cast y)) (@Transfer.tr_std q2.stage Type ℚ) q21 :)
                     have q24 := Transfer.tr_all _ _ (fun (x : Obj.El (fixed ℚ)) => ∀ (y : Obj.El (fixed ℚ)), hratCast (x + y) = HAdd.hAdd (α := Hy α) (hratCast x) (hratCast y)) (fun (i : ShelfModel.Sample) (x : ℚ) => ∀ (y : ℚ), Rat.cast
                       (x + y) = HAdd.hAdd (α := α) (Rat.cast x) (Rat.cast y)) (@Transfer.tr_std ShelfModel.Stage.first Type ℚ) q23
                     exact Transfer.finish _ _ q24 (fun (q25 : ShelfModel.Sample) => q0))); simp
  map_mul' := by (suffices q0 : ∀ (x : ℚ), ∀ (y : ℚ), @Eq α (@Rat.cast α _ (@HMul.hMul ℚ ℚ ℚ (@instHMul ℚ Rat.semiring.toMonoidWithZero.toMulOneClass.toMul) x y)) (@HMul.hMul α α α
                    (@instHMul α Field.toSemifield.toDivisionSemiring.toMonoidWithZero.toMulOneClass.toMul) (Rat.cast x) (Rat.cast y)) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 _
                     have q23 := fun (q1 : Obj.El (fixed ℚ)) (q2 : Reidx ShelfModel.Stage.first) (q3 : ShelfModel.Sample → ℚ) (q4 : Rep q2.stage q1 q3) => have q15 := (@hratCast._proof_1 α qi1.toDivisionRing.toRatCast q1 :);
                       have q21 := (fun (q5 : Obj.El (fixed ℚ)) (q6 : Reidx q2.stage) (q7 : ShelfModel.Sample → ℚ) (q8 : Rep q6.stage q5 q7) => have q9 := (@hratCast._proof_1 α qi1.toDivisionRing.toRatCast (q1 * q5) :);
                       have q10 := (@instMulHy._proof_1 ℚ Rat.semiring.toMonoidWithZero.toMulOneClass.toMul q1 q5 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℚ) (fixed ℚ) _ q1 _ (fun i => q3 (q6.run i))
                       (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q4 q6) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℚ) (fixed ℚ) _ q5 _ q7 q11 q8 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℚ) (fixed ℚ) _
                       (q1 * q5) _ (fun i => q3 (q6.run i) * q7 i) (@Transfer.Prog.models_empty q6.stage) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q12) :);
                       have q14 := (@instMulHy._proof_1 α Field.toSemifield.toDivisionSemiring.toMonoidWithZero.toMulOneClass.toMul (hratCast q1) (hratCast q5) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _
                       (hratCast q1) _ (fun i => Rat.cast (q3 (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q11) :); have q17 := (@hratCast._proof_1 α qi1.toDivisionRing.toRatCast q5 :);
                       have q18 := (Transfer.Prog.models_push _ (fun ρ => ℚ) (fixed ℚ) _ q5 _ q7 (@Transfer.Prog.models_empty q6.stage) q8 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (hratCast q5) _ (fun i =>
                       Rat.cast (q7 i)) q16 (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q18) :); (Transfer.tr_eq _ _ (hratCast (q1 * q5)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q13) (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q19) :) :);
                       (@Transfer.tr_all q2.stage (fixed ℚ) (fun i => ℚ) (fun (y : Obj.El (fixed ℚ)) => hratCast (q1 * y) = HMul.hMul (α := Hy α) (hratCast q1) (hratCast y)) (fun (i : ShelfModel.Sample) (y : ℚ) => Rat.cast
                          (q3 i * y) = HMul.hMul (α := α) (Rat.cast (q3 i)) (Rat.cast y)) (@Transfer.tr_std q2.stage Type ℚ) q21 :)
                     have q24 := Transfer.tr_all _ _ (fun (x : Obj.El (fixed ℚ)) => ∀ (y : Obj.El (fixed ℚ)), hratCast (x * y) = HMul.hMul (α := Hy α) (hratCast x) (hratCast y)) (fun (i : ShelfModel.Sample) (x : ℚ) => ∀ (y : ℚ), Rat.cast
                       (x * y) = HMul.hMul (α := α) (Rat.cast x) (Rat.cast y)) (@Transfer.tr_std ShelfModel.Stage.first Type ℚ) q23
                     exact Transfer.finish _ _ q24 (fun (q25 : ShelfModel.Sample) => q0))); simp

@[simp] theorem hratCastHom_apply (x : X) : hratCastHom α x = hratCast x := rfl

@[simp, norm_cast] theorem hratCast_zero :
    (hratCast 0 : K) = 0 :=
  map_zero (hratCastHom α)

@[simp, norm_cast] theorem hratCast_one :
    (hratCast 1 : K) = 1 :=
  map_one (hratCastHom α)

@[simp, norm_cast] theorem hratCast_natCast (n : ℕ) :
    (hratCast ↑n : K) = ↑n :=
  map_natCast (hratCastHom α) _

@[simp, norm_cast] theorem hratCast_ofNat (n : ℕ) [n.AtLeastTwo] :
    (hratCast (ofNat(n)) : K) = ofNat(n) :=
  map_ofNat (hratCastHom α) _

@[simp, norm_cast] theorem hratCast_intCast (n : ℤ) :
    (hratCast ↑n : K) = ↑n :=
  map_intCast (hratCastHom α) _

omit [CharZero α] in
@[simp, norm_cast] theorem hratCast_hnatCast (x : ℕˢ) :
    (hratCast ↑x : K) = ↑x := by (suffices q0 : ∀ (x : ℕ), Eq.{u + 1} (α := α) (Rat.cast (Nat.cast x)) (Nat.cast x) from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1
                                     have q4 := @hratCast._proof_1 α qi1.toDivisionRing.toRatCast (hnatCast x)
                                     have q8 := @hnatCast._proof_1 α qi1.toDivisionRing.toAddGroupWithOne.toNatCast x
                                     have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q2
                                       (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℚ Rat.instNatCast x) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℚ) (fixed ℚ) _
                                       (hnatCast x) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.tr_eq _ _ (hratCast (hnatCast x)) (hnatCast x) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q7)
                                       (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q5) :); have q11 := (Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0 (q2 q10)) :); (Transfer.doneBase q1 _ q11 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q12 :)
                                     exact Transfer.doneClose _ _ q14); clear x; intro x); simp

omit [CharZero α] in
@[simp, norm_cast] theorem hratCast_hintCast (x : ℤˢ) :
    (hratCast ↑x : K) = ↑x := by (suffices q0 : ∀ (x : ℤ), Eq.{u + 1} (α := α) (Rat.cast (Int.cast x)) (Int.cast x) from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1
                                     have q4 := @hratCast._proof_1 α qi1.toDivisionRing.toRatCast (hintCast x)
                                     have q8 := @hintCast._proof_1 α qi1.toDivisionRing.toAddGroupWithOne.toIntCast x
                                     have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ q2
                                       (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℚ Rat.instIntCast x) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℚ) (fixed ℚ) _
                                       (hintCast x) _ (fun i => Int.cast (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.tr_eq _ _ (hratCast (hintCast x)) (hintCast x) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q7)
                                       (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q5) :); have q11 := (Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0 (q2 q10)) :); (Transfer.doneBase q1 _ q11 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q12 :)
                                     exact Transfer.doneClose _ _ q14); clear x; intro x); simp

@[norm_cast] theorem hratCast_add (x y : X) :
    (hratCast (x+y) : K) = (↑x : K) + ↑y :=
  map_add (hratCastHom α) _ _

@[norm_cast] theorem hratCast_mul (x y : X) :
    (hratCast (x*y) : K) = (↑x : K) * ↑y :=
  map_mul (hratCastHom α) _ _

@[norm_cast] theorem hratCast_sub (x y : X) :
    (hratCast (x-y) : K) = (↑x : K) - ↑y :=
  map_sub (hratCastHom α) _ _

@[norm_cast] theorem hratCast_div (x y : X) :
    (hratCast (x/y) : K) = (↑x : K) / ↑y := by (suffices q0 : ∀ (x y : ℚ), Rat.cast (x / y) = HDiv.hDiv (α := α) (Rat.cast x) (Rat.cast y) from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1 _
                                                   have q6 := @hratCast._proof_1 α qi1.toDivisionRing.toRatCast (x / y)
                                                   have q11 := @instDivHy._proof_1 α qi1.toDivisionRing.toDivInvMonoid.toDiv (hratCast x) (hratCast y)
                                                   have q12 := @hratCast._proof_1 α qi1.toDivisionRing.toRatCast x
                                                   have q14 := @hratCast._proof_1 α qi1.toDivisionRing.toRatCast y
                                                   have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℚ) (q3 : Rep q1 x q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℚ) (fixed ℚ) _ x _ q2
                                                     (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (hratCast x) _ (fun i => Rat.cast (q2 i)) (@Transfer.Prog.models_empty q1)
                                                     (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q7) :); have q21 := (fun (q4 : ShelfModel.Sample → ℚ) (q5 : Rep q1 y q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℚ)
                                                     (fixed ℚ) _ y _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instDivHy._proof_1 ℚ Rat.instDiv x y) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℚ)
                                                     (fixed ℚ) _ (x / y) _ (fun i => q2 i / q4 i) (@Transfer.Prog.models_empty q1) q9 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℚ) (fixed ℚ) _ y _ q4
                                                     (@Transfer.Prog.models_empty q1) q5 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (hratCast y) _ (fun i => Rat.cast (q4 i)) q13
                                                     (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q15) :); have q17 := (Transfer.tr_eq _ _ (hratCast (x / y)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q10)
                                                     (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q16) :); have q19 := (fun (q18 : ShelfModel.Sample) => q0 (q2 q18) (q4 q18) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q17 q19) :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℚ) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℚ) q23 :)
                                                   exact Transfer.doneClose _ _ q25); clear x y; intro x y); simp

@[simp, norm_cast] theorem hratCast_neg (x : X) :
    (hratCast (-x) : K) = -(↑x : K) :=
  map_neg (hratCastHom α) _

@[norm_cast] theorem hratCast_pow (x : X) (n : ℕ) :
    (hratCast (x^n) : K) = (↑x : K)^n :=
  map_pow (hratCastHom α) _ _

@[norm_cast] theorem hratCast_hpow (x : X) (n : ℕˢ) :
    (hratCast (x^n) : K) = (↑x : K)^n := by (suffices q0 : ∀ (x : ℚ) (n : ℕ), Rat.cast (x ^ n) = HPow.hPow (α := α) (Rat.cast x) n from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 _
                                                have q6 := @hratCast._proof_1 α qi1.toDivisionRing.toRatCast (x ^ n)
                                                have q11 := @instPowHy._proof_1 α ℕ NPow.toPow (hratCast x) n
                                                have q12 := @hratCast._proof_1 α qi1.toDivisionRing.toRatCast x
                                                have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → ℚ) (q3 : Rep q1 x q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℚ) (fixed ℚ) _ x _ q2
                                                  (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (hratCast x) _ (fun i => Rat.cast (q2 i)) (@Transfer.Prog.models_empty q1)
                                                  (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q7) :); have q19 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                  (fixed ℕ) _ n _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℚ ℕ Rat.instPowNat x n) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℚ)
                                                  (fixed ℚ) _ (x ^ n) _ (fun i => q2 i ^ q4 i) (@Transfer.Prog.models_empty q1) q9 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q13 q5 :);
                                                  have q15 := (Transfer.tr_eq _ _ (hratCast (x ^ n)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q10) (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q14) :); have q17 := (fun
                                                  (q16 : ShelfModel.Sample) => q0 (q2 q16) (q4 q16) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q15 q17) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℚ) q21 :)
                                                exact Transfer.doneClose _ _ q23); clear x n; intro x n); exact map_pow (Rat.castHom α) _ _

@[simp, norm_cast] theorem hratCast_inj {x y : X} :
    (x : K) = ↑y ↔ x = y := by (suffices q0 : ∀ {x y : ℚ}, Eq.{u + 1} (α := α) (Rat.cast x) (Rat.cast y) ↔ x = y from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1 _
                                   have q6 := @hratCast._proof_1 α qi1.toDivisionRing.toRatCast x
                                   have q8 := @hratCast._proof_1 α qi1.toDivisionRing.toRatCast y
                                   have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → ℚ) (q3 : Rep q1 x q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℚ) (fixed ℚ) _ x _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q15 := (fun (q4 : ShelfModel.Sample → ℚ) (q5 : Rep q1 y q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℚ) (fixed ℚ) _ y _ q4
                                     (@Transfer.Prog.models_empty q1) q5 :); have q10 := (Transfer.tr_eq _ _ (hratCast x) (hratCast y) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q7) (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q9) :);
                                     have q11 := (Transfer.tr_iff _ _ _ _ q10 (Transfer.tr_eq _ _ _ _ _ _ q3 q5) :); have q13 := (fun (q12 : ShelfModel.Sample) => @q0 (q2 q12) (q4 q12) :); (Transfer.doneBase q1 _
                                     (Transfer.finish _ _ q11 q13) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℚ) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℚ) q17 :)
                                   exact Transfer.doneClose _ _ q19); clear x y; intro x y); simp

variable [LinearOrder α] [IsStrictOrderedRing α]

omit [CharZero α]
theorem hratCast_strictMono : StrictMono (hratCast : X → K) := by
  intro x y
  (suffices q0 : ∀ ⦃x7 : ℚ⦄, ∀ ⦃x8 : ℚ⦄, (@LT.lt ℚ Rat.instPreorder.toLT x7 x8) → @LT.lt α _ (Rat.cast x7) (Rat.cast x8) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _
      have q9 := @hratCast._proof_1 α qi1.toDivisionRing.toRatCast x
      have q11 := @hratCast._proof_1 α qi1.toDivisionRing.toRatCast y
      have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → ℚ) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℚ) (fixed ℚ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q10 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (hratCast x) _ (fun i => Rat.cast (q2 i)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q6) :); have q18 := (fun
        (q4 : ShelfModel.Sample → ℚ) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℚ) (fixed ℚ) _ y _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
        have q12 := (Transfer.Prog.models_push _ (fun ρ => ℚ) (fixed ℚ) _ y _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => α) (fixed α) _ (hratCast y) _ (fun i => Rat.cast (q4 i)) q10
        (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q12) :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q13 :); have q16 := (fun (q15 : ShelfModel.Sample) => @q0 (q2 q15) (q4 q15) :); have q17 := (Transfer.finish _ _
        (Transfer.tr_arrow _ _ _ _ q8 q14) q16 :); (Transfer.doneBase q1 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℚ) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℚ) q20 :)
      exact Transfer.doneClose _ _ q22); clear x y; intro x y)
  exact Rat.cast_lt.mpr

@[simp, norm_cast] theorem hratCast_le {x y : X} :
    (x : K) ≤ ↑y ↔ x ≤ y := hratCast_strictMono.le_iff_le

@[simp, norm_cast] theorem hratCast_lt {x y : X} :
    (x : K) < ↑y ↔ x < y := hratCast_strictMono.lt_iff_lt

end

theorem hnat_lt {x y : ℕˢ} : x < y ↔ x + 1 ≤ y := by (suffices q0 : ∀ {x y : ℕ}, x < y ↔ x + 1 ≤ y from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q2
                                                           (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q6 (@Transfer.tr_std q1 ℕ 1) :);
                                                           have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat x 1) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (x + 1) _ (fun i =>
                                                           q2 i + 1) (@Transfer.Prog.models_empty q1) q10 :); have q17 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                           (fixed ℕ) _ y _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                           (fixed ℕ) _ y _ q4 q11 q5 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12 :); have q15 := (fun (q14 : ShelfModel.Sample) => @q0 (q2 q14) (q4 q14) :);
                                                           have q16 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q8 q13) q15 :); (Transfer.doneBase q1 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                           (@Transfer.tr_std q1 Type ℕ) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
                                                         exact Transfer.doneClose _ _ q21); clear x y; intro x y); omega
theorem hint_lt {x y : ℤˢ} : x < y ↔ x + 1 ≤ y := by (suffices q0 : ∀ {x y : ℤ}, x < y ↔ x + 1 ≤ y from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ q2
                                                           (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 1 _ (fun i => 1) q6 (@Transfer.tr_std q1 ℤ 1) :);
                                                           have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd x 1) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (x + 1) _ (fun i =>
                                                           q2 i + 1) (@Transfer.Prog.models_empty q1) q10 :); have q17 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                                           (fixed ℤ) _ y _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                                           (fixed ℤ) _ y _ q4 q11 q5 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12 :); have q15 := (fun (q14 : ShelfModel.Sample) => @q0 (q2 q14) (q4 q14) :);
                                                           have q16 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q8 q13) q15 :); (Transfer.doneBase q1 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                           (@Transfer.tr_std q1 Type ℤ) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q19 :)
                                                         exact Transfer.doneClose _ _ q21); clear x y; intro x y); omega

theorem hnat_std {m : ℕˢ} {n : ℕ} (h : m ≤ n) : ∃ k : ℕ, m = ↑k := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    (suffices q0 : ∀ {m : ℕ}, m ≤ Nat.cast 0 → m = Nat.cast 0 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Nat.cast 0) _ (fun i => Nat.cast 0) q4 (@Transfer.tr_std q1 ℕ (Nat.cast 0)) :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :);
          have q12 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), q2 (q7.run i) ≤ Nat.cast 0) => have q9 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q3 q7) (@Transfer.tr_std q7.stage ℕ (Nat.cast 0)) :);
          have q11 := (Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0 (q8 q10)) :); (Transfer.doneBase q7.stage _ q11 :) :); (Transfer.dischargeProof _ _ _ h _ q6 q12 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :)
        exact Transfer.doneClose _ _ q15); clear m h; intro m h)
    simpa using h
  | succ n ih =>
    rcases h.eq_or_lt with e|l
    · exact ⟨_,e⟩
    · apply ih
      (suffices q0 : ∀ {x7 : ℕ}, (@LT.lt ℕ Nat.instPartialOrder.toLT x7 (Nat.cast (n + 1))) → x7 ≤ Nat.cast n from (by
          set_option backward.isDefEq.respectTransparency false in
          have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Nat.cast (n + 1)) _ (fun i => Nat.cast (n + 1)) q4 (@Transfer.tr_std q1 ℕ (Nat.cast (n + 1))) :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            ρ.1.2 < ρ.2) _ _ q5 :); have q14 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), q2 (q7.run i) < Nat.cast (n + 1)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q2 (q7.run i))
            (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Nat.cast n) _ (fun i => Nat.cast n) q9 (@Transfer.tr_std q7.stage ℕ (Nat.cast n)) :);
            have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q10 :); have q13 := (Transfer.finish _ _ q11 (fun (q12 : ShelfModel.Sample) => q0 (q8 q12)) :); (Transfer.doneBase q7.stage _ q13 :) :);
            (Transfer.dischargeProof _ _ _ l _ q6 q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
          exact Transfer.doneClose _ _ q17); clear m ih h l; intro m l)
      exact Nat.le_of_lt_succ l

theorem std_lt_idx (n : ℕ) : std n < idx := by
  have t : atIndex (n < ·) idx :=
    (atIndex_idx _).mpr (ShelfModel.idx_ge (fun _ => n+1))
  (suffices q0 : ∀ (capture : ℕ), n < capture → n < capture from (by
      set_option backward.isDefEq.respectTransparency false in
      have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 idx q2) => have q11 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), n < q2 (q4.run i)) =>
        have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std n) _ (fun i => n) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℕ n) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ idx _ (fun i => q2 (q4.run i)) q6 (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q10 := (Transfer.finish _ _ q8 (fun (q9 : ShelfModel.Sample) => q0 _ (q5 q9)) :);
        (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.dischargeProof _ _ _ t _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q11 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :)
      exact Transfer.doneClose _ _ q15); clear t; intro capture t)
  exact t

end OAI.NumberTheory.RankCircuits.NSA
