-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Op.Basic

/-!
# Structural parameters and powers

Bundled parameters shared in a square. Choose prime powers of any prescribed signed cost in
an additive way; we will prove the choice specification for infinite precision.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits NSA Growth

structure Script where
  K : Type
  [field : Field K]
  [numberField : NumberField K]
  [galois : IsGalois ℚ K]
  S : NSA.Obj.{0}
  n : ℕˢ
  [idx : HIdx S]
  [ne : Nonempty S]
  [fits : Fits S n]

attribute [instance] Script.field Script.numberField Script.galois Script.idx Script.ne
  Script.fits

def qExponent (n : ℕˢ) (p : Nat.Primes) : ℝ →+ ℤˢ :=
  Classical.epsilon fun f => ∀ d : ℝ,
    HasSt ((f d : ℝˢ) / n) (d / Real.log p.val)

def qScalar {K : Type} [Field K] (n : ℕˢ) (p : Nat.Primes) (d : ℝ) : Hy K :=
  Transfer.Prog.read ((_ : PUnit.{1}) × ℤ) (fun ρ => K) (fun ρ => Nat.cast p.val ^ (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty ((delta% (qExponent n p).toZeroHom.1) d)) (fixed K) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qqi1
       have qq8 := fun (qq1 : ShelfModel.Stage) => have qq6 := (fun (qq2 : ShelfModel.Sample → ℤ) (qq3 : Rep qq1 ((qExponent n p).toFun d) qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _
         ((qExponent n p).toFun d) _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.fits _ (fun ρ => K) ((fun ρ => Nat.cast p.val ^ ρ.2 : ((_ : PUnit.{1}) × ℤ → K)) :) _ (fixed K) _ qq4
         (@Transfer.tr_std qq1 Type K) :); (Transfer.doneBase qq1 _ qq5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℤ) qq6 :)
       exact Transfer.doneClose _ _ qq8))

namespace Op
variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]

def qpow (n : ℕˢ) (p : Nat.Primes) (d : ℝ) : Op S K G := scalar (qScalar n p d)

def DivAt (n : ℕˢ) {p : Nat.Primes} (v : FinEmb K p) (d : ℝ) (A : Op S K G) : Prop :=
  (qpow n p (-d) * A).IntegralAt v

end Op
end OAI.NumberTheory.ShaFiniteness
