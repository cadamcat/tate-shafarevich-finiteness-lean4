-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.SAM.Deck
public import OAI.NumberTheory.EllipticRank.SAM.Clock

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale}

open scoped Clock
variable {I J : Obj.{0}} {n m : ℕˢ}

/-- Exactly b bits. -/
def Bits (I : Obj.{0}) (b : ℕˢ) := hcard I = 2^b

namespace Bits

theorem finite (x : Bits I n) : HFinite I := by
  unfold Bits at x
  (suffices q0 : ∀ {I : Type} {n : ℕ}, Nat.card I = Nat.cast (nat_lit 2) ^ n → Finite I from (by
      set_option backward.isDefEq.respectTransparency false in
      have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q6 :); have q17 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q9 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 n) _ (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q5) :); have q15 := (fun
        (q10 : Reidx q1) (q11 : (∀ (i : ShelfModel.Sample), Nat.card (q2 (q10.run i)) = Nat.cast 2 ^ q4 (q10.run i) :)) => have q12 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q10))) :); have q14 := (Transfer.finish _ _ q12 (fun (q13 : ShelfModel.Sample) => q0 (q11 q13)) :); (Transfer.doneBase q10.stage _ q14 :) :);
        (Transfer.dischargeProof _ _ _ x _ (Transfer.tr_eq _ _ (hcard I) _ _ _ q7 q9) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q19 :)
      exact Transfer.doneClose _ _ q21); clear I n finite x; intro I n x)
  by_contra f
  have : Infinite I := not_finite_iff_infinite.mp f
  exact (pow_ne_zero n (by decide : (2:ℕ) ≠ 0)) (x.symm.trans (Nat.card_eq_zero_of_infinite))

theorem ne (x : Bits I n) : Nonempty I := by
  have := x.finite
  unfold Bits at x
  (suffices q0 : ∀ {I : Type} {n : ℕ}, Nat.card I = Nat.cast (nat_lit 2) ^ n → Finite I → Nonempty I from (by
      set_option backward.isDefEq.respectTransparency false in
      have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q6 :); have q22 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q9 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 n) _ (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q5) :); have q20 := (fun
        (q10 : Reidx q1) (q11 : (∀ (i : ShelfModel.Sample), Nat.card (q2 (q10.run i)) = Nat.cast 2 ^ q4 (q10.run i) :)) => have q12 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q10))) :); have q19 := (fun (q13 : Reidx q10.stage) (q14 : ∀ (i : ShelfModel.Sample), Finite (q2 (q10.run (q13.run i)))) =>
        have q15 := (Transfer.tr_nonempty _ _ (Rep.reidx (Rep.reidx q3 q10) q13) :); have q17 := (fun (q16 : ShelfModel.Sample) => q0 (q11 (q13.run q16)) (q14 q16) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q15 q17) :) :);
        (Transfer.dischargeProof _ _ _ this _ q12 q19 :) :); (Transfer.dischargeProof _ _ _ x _ (Transfer.tr_eq _ _ (hcard I) _ _ _ q7 q9) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q24 :)
      exact Transfer.doneClose _ _ q26); clear I n ne x this; intro I n x this)
  by_contra! h; simp at x
  exact (pow_ne_zero n (by decide : (2:ℕ) ≠ 0)) x.symm

theorem prod (x : Bits I n) (y : Bits J m) : Bits (I ×ᵢ J) (n+m) := by
  unfold Bits at *
  (suffices q0 : ∀ {I : Type} {n : ℕ}, Nat.card I = Nat.cast (nat_lit 2) ^ n → ∀ {J : Type} {m : ℕ}, Nat.card J = Nat.cast (nat_lit 2) ^ m → Nat.card (I × J) = Nat.cast (nat_lit 2) ^ (n + m) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q6 :); have q44 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q9 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 n) _ (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q5) :); have q42 := (fun
        (q10 : Reidx q1) (q11 : (∀ (i : ShelfModel.Sample), Nat.card (q2 (q10.run i)) = Nat.cast 2 ^ q4 (q10.run i) :)) => have q40 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q10.stage J q12) =>
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ q12 (@Transfer.Prog.models_empty q10.stage) q13 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 J) _ q16 :); have q38 := (fun
        (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q10.stage m q14) => have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 m) _ (@Transfer.Prog.models_push _ _ _ _ _ m _ q14 (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std _ ℕ _)) q15) :); have q36 := (fun (q19 : Reidx q10.stage) (q20 : (∀ (i : ShelfModel.Sample), Nat.card (q12 (q19.run i)) = Nat.cast 2 ^ q14
        (q19.run i) :)) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q10.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q10) q19) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q12 (q19.run i)) q21 (Rep.reidx q13 q19) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj I J) _ (fun i => q2 (q10.run (q19.run i)) × q12 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) q23 :);
        have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (ProdObj I J)) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q19.stage)
        (@Transfer.tr_std q19.stage ℕ (Nat.cast 2)) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q10.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q5 q10) q19) :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q14 (q19.run i)) q27 (Rep.reidx q15 q19) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n m) _ q28 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n + m) _ (fun i => q4 (q10.run (q19.run i)) + q14 (q19.run i)) q26 q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2
        (n + m)) _ q30 :); have q32 := (Transfer.tr_eq _ _ (hcard (ProdObj I J)) _ _ _ q25 q31 :); have q34 := (fun (q33 : ShelfModel.Sample) => q0 (q11 (q19.run q33)) (q20 q33) :); (Transfer.doneBase q19.stage _
        (Transfer.finish _ _ q32 q34) :) :); (Transfer.dischargeProof _ _ _ y _ (Transfer.tr_eq _ _ (hcard J) _ _ _ q17 q18) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type ℕ) q38 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage (Type 1) Type) q40 :) :); (Transfer.dischargeProof _ _ _ x _ (Transfer.tr_eq _ _ (hcard I) _ _ _ q7 q9) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q46 :)
      exact Transfer.doneClose _ _ q48); clear I J n m prod x y; intro I n x J m y); rw [Nat.card_prod,x,y,pow_add]

theorem deck (x : Bits I n) (m : ℕˢ) : Bits (Deck m I) (n*m) := by
  unfold Bits at *; (suffices q0 : ∀ {I : Type} {n : ℕ}, Nat.card I = Nat.cast (nat_lit 2) ^ n → ∀ (m : ℕ), Nat.card (Fin m → I) = Nat.cast (nat_lit 2) ^ (n * m) from (by
                        set_option backward.isDefEq.respectTransparency false in
                        have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
                          (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q6 :); have q35 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) =>
                          have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 n) _ (@Transfer.Prog.models_push q1 _ _ _ _ n _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
                          (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q5) :); have q33 := (fun (q10 : Reidx q1) (q11 : (∀ (i : ShelfModel.Sample), Nat.card (q2 (q10.run i)) = Nat.cast 2 ^ q4 (q10.run i) :)) =>
                          have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std q10.stage ℕ (Nat.cast 2)) :);
                          have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q5 q10) :); have q31 := (fun (q12 : ShelfModel.Sample → ℕ)
                          (q13 : Rep q10.stage m q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q12 (@Transfer.Prog.models_empty q10.stage) q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
                          Fin ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin m) _ (fun i => Fin (q12 i)) (@Transfer.Prog.models_empty q10.stage) q15 :);
                          have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q10.run i)) q16 (Rep.reidx q3 q10) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
                          ρ.1.2 → ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Deck m I) _ (fun i => Fin (q12 i) → q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) q18 :);
                          have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Deck m I)) _ q19 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q12 q22 q13 :);
                          have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat n m) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n * m) _ (fun i => q4
                          (q10.run i) * q12 i) q21 q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (n * m)) _ q25 :); have q27 := (Transfer.tr_eq _ _ (hcard (Deck m I)) _ _ _ q20 q26 :);
                          have q29 := (fun (q28 : ShelfModel.Sample) => q0 (q11 q28) (q12 q28) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q27 q29) :) :); (Transfer.dischargeFixed _ _ _ _ _
                          (@Transfer.tr_std q10.stage Type ℕ) q31 :) :); (Transfer.dischargeProof _ _ _ x _ (Transfer.tr_eq _ _ (hcard I) _ _ _ q7 q9) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q35 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q37 :)
                        exact Transfer.doneClose _ _ q39); clear I n deck x m; intro I n x m); rw [Nat.card_fun,Nat.card_fin,x,pow_mul]

theorem bit : Bits Bit 1 := by unfold Bits; (suffices q0 : @Eq ℕ (Nat.card Bool) (@HPow.hPow ℕ ℕ ℕ _ (Nat.cast (nat_lit 2)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                have q2 := @Transfer.tr_std ShelfModel.Stage.first Type Bool
                                                have q3 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q1 q2
                                                have q4 := Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Bit) _ q3
                                                have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                have q6 := Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q1
                                                  (@Transfer.tr_std _ ℕ _)) (@Transfer.tr_std _ ℕ _))
                                                exact Transfer.finish _ _ (Transfer.tr_eq _ _ (hcard Bit) _ _ _ q4 q6) (fun (q7 : ShelfModel.Sample) => q0))); simp

theorem fin (n : ℕˢ) : Bits (HFin (2^n)) n := hcard_hFin _

theorem onto (x : Bits I n) (y : Bits J m) (le : m ≤ n) :
    ∃ g : I ⟶ᵢ J, Balanced g := by
  have a := x.finite; have b := y.finite
  unfold Bits at *
  (suffices q0 : ∀ {I : Type} {n : ℕ}, Nat.card I = Nat.cast (nat_lit 2) ^ n → ∀ {J : Type} {m : ℕ}, Nat.card J = Nat.cast (nat_lit 2) ^ m → Finite I → Finite J → m ≤ n → ∃ (g : I → J), Std.Balanced g from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q73 := fun (q1 : ShelfModel.Stage) => have q71 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q7 :); have q69 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 n q5) => have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 n) _
        (@Transfer.Prog.models_push q1 _ _ _ _ n _ q5 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q6) :); have q67 := (fun (q11 : Reidx q1)
        (q12 : (∀ (i : ShelfModel.Sample), Nat.card (q2 (q11.run i)) = Nat.cast 2 ^ q5 (q11.run i) :)) => have q65 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q11.stage J q13) => have q17 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ J _ q13 (@Transfer.Prog.models_empty q11.stage) q14 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 J) _ q17 :); have q63 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q11.stage m q15) =>
        have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 m) _ (@Transfer.Prog.models_push _ _ _ _ _ m _ q15 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q11.stage)
        (@Transfer.tr_std _ ℕ _)) q16) :); have q61 := (fun (q20 : Reidx q11.stage) (q21 : (∀ (i : ShelfModel.Sample), Nat.card (q13 (q20.run i)) = Nat.cast 2 ^ q15 (q20.run i) :)) => have q22 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ I _ (fun i => q2 (q11.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q3 q11) q20) :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q22 :); have q59 := (fun
        (q24 : Reidx q20.stage) (q25 : ∀ (i : ShelfModel.Sample), Finite (q2 (q11.run (q20.run (q24.run i))))) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q13 (q20.run (q24.run i)))
        (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q14 q20) q24) :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q26 :); have q57 := (fun (q28 : Reidx q24.stage)
        (q29 : ∀ (i : ShelfModel.Sample), Finite (q13 (q20.run (q24.run (q28.run i))))) => have q30 := (Rep.reidx (Rep.reidx (Rep.reidx q16 q20) q24) q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i =>
        q15 (q20.run (q24.run (q28.run i)))) (@Transfer.Prog.models_empty q28.stage) q30 :); have q32 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q11) q20) q24) q28 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ (fun i => q5 (q11.run (q20.run (q24.run (q28.run i))))) q31 q32 :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q33 :); have q38 := (Rep.reidx (Rep.reidx (Rep.reidx q14 q20) q24) q28 :);
        have q56 := (fun (q35 : Reidx q28.stage) (q36 : ∀ (i : ShelfModel.Sample), q15 (q20.run (q24.run (q28.run (q35.run i)))) ≤ q5 (q11.run (q20.run (q24.run (q28.run (q35.run i)))))) => have q37 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ I _ (fun i => q2 (q11.run (q20.run (q24.run (q28.run (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (Rep.reidx
        (Rep.reidx q3 q11) q20) q24) q28) q35) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q13 (q20.run (q24.run (q28.run (q35.run i))))) q37 (Rep.reidx q38 q35) :);
        have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :); have q50 := (fun (q41 : Obj.El (Arr I J)) (q42 : Reidx q35.stage) (q43 : (i : ShelfModel.Sample) → q2 (q11.run (q20.run (q24.run (q28.run (q35.run
        (q42.run i)))))) → q13 (q20.run (q24.run (q28.run (q35.run (q42.run i)))))) (q44 : Rep q42.stage q41 q43) => have q45 := (Rep.reidx (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (Rep.reidx
        (Rep.reidx q3 q11) q20) q24) q28) q35) q42 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q11.run (q20.run (q24.run (q28.run (q35.run (q42.run i)))))))
        (@Transfer.Prog.models_empty q42.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q13 (q20.run (q24.run (q28.run (q35.run (q42.run i)))))) q46 (@Rep.reidx _ q4 _ J _
        (Rep.reidx q38 q35) q42) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I J) _ q41 _ q43 q47 q44 :); (Transfer.Prog.tr_readProp _ (fun ρ => Std.Balanced ρ.2) _ _ q48 :) :);
        have q51 := (@Transfer.tr_ex q35.stage (Arr I J) (fun i => q2 (q11.run (q20.run (q24.run (q28.run (q35.run i))))) → q13 (q20.run (q24.run (q28.run (q35.run i))))) (fun g => Balanced g) (fun i g => Std.Balanced g) q40 q50 :);
        have q54 := (fun (q52 : ShelfModel.Sample) => q0 (q12 (q20.run (q24.run (q28.run (q35.run q52))))) (q21 (q24.run (q28.run (q35.run q52)))) (q25 (q28.run (q35.run q52))) (q29 (q35.run q52)) (q36 q52) :);
        (Transfer.doneBase q35.stage _ (Transfer.finish _ _ q51 q54) :) :); (Transfer.dischargeProof _ _ _ le _ q34 q56 :) :); (Transfer.dischargeProof _ _ _ b _ (Transfer.tr_fact (IsHFinite J) _ q27) q57 :) :);
        (Transfer.dischargeProof _ _ _ a _ (Transfer.tr_fact (IsHFinite I) _ q23) q59 :) :); (Transfer.dischargeProof _ _ _ y _ (Transfer.tr_eq _ _ (hcard J) _ _ _ q18 q19) q61 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q11.stage Type ℕ) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage (Type 1) Type) q65 :) :); (Transfer.dischargeProof _ _ _ x _ (Transfer.tr_eq _ _ (hcard I) _ _ _ q8 q10) q67 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q71 :)
      exact Transfer.doneClose _ _ q73); clear I J n m onto x y le a b; intro I n x J m y a b le)
  apply Std.Balanced.of_dvd
  rw [x,y]; exact pow_dvd_pow _ le

end Bits

/-- Dyadic, with O(R) bits. -/
def Budget (I : Obj.{0}) (R : ℝˢ) := ∃ n : ℕˢ, Bits I n ∧ (n:ℝˢ) ≼ R

variable {R S : ℝˢ}

namespace Budget

theorem finite (x : Budget I R) : HFinite I :=
  let ⟨_,h,_⟩ := x; h.finite

theorem ne (x : Budget I R) : Nonempty I :=
  let ⟨_,h,_⟩ := x; h.ne

theorem test (x : Budget I R) (c : Clock G) (h : R ≼ (c.q : ℝˢ)^10) : Testable I := by
  have := x.finite
  obtain ⟨n,b,u⟩ := x
  exact c.testable (n:=n) b.le (by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                    have q7 := fun (q3 : (Tropic.Good q5 false false (hnatCast (Clock.q c) ^ 10) :)) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))) (@Iff.mp _ _
                                      (@Tropic.Step.pow_zero_link q5 _ _ 9 rfl) q3)
                                    have q10 := Tropic.spot_intro q5 (({ base := 7, env := Tropic.fork q5 0 (fun h => hnatCast (Clock.q c) ^ 10) (Tropic.fork q5 1 (fun h => hnatCast n) fun h => R) } : (Tropic.Basis q5)) :) 2 R 7 rfl rfl
                                    have q11 := Tropic.spot_intro q5 (({ base := 7, env := Tropic.fork q5 0 (fun h => hnatCast (Clock.q c) ^ 10) (Tropic.fork q5 1 (fun h => hnatCast n) fun h => R) } : (Tropic.Basis q5)) :) 0 ((hnatCast
                                      (Clock.q c) ^ 10 : (Hy ℝ)) :) 7 rfl rfl
                                    have q14 := Tropic.spot_intro q5 (({ base := 7, env := Tropic.fork q5 0 (fun h => hnatCast (Clock.q c) ^ 10) (Tropic.fork q5 1 (fun h => hnatCast n) fun h => R) } : (Tropic.Basis q5)) :) 1
                                      (hnatCast n) 7 rfl rfl
                                    have q15 := Tropic.checked q5 (({ base := 7, env := Tropic.fork q5 0 (fun h => hnatCast (Clock.q c) ^ 10) (Tropic.fork q5 1 (fun h => hnatCast n) fun h => R) } : (Tropic.Basis q5)) :) (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                    have q17 := fun (q1 : ¬Grow (OfNat.ofNat (nat_lit 2)) (hnatCast n) (HPow.hPow (α := Hy ℝ) (hnatCast (Clock.q c)) (OfNat.ofNat (nat_lit 10)))) => have q8 := (Tropic.Step.cmp_z q5 (Tropic.Step.two q5)
                                      (hnatCast n) ((hnatCast (Clock.q c) ^ 10 : (Hy ℝ)) :) q1 :); have q9 := (Tropic.Step.cmp_link q5 (Tropic.Step.two q5) (hnatCast n) R u q8 :); have q12 := (Tropic.Mag.weak _ _ _
                                      (Tropic.Step.two q5) _ _ q10 _ _ q11 h q9 (Tropic.Mag.rootMark q5 (Tropic.Step.two q5)) :); have q13 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _
                                      (@Tropic.spot_intro q5 _ 1 _ 7 rfl rfl) _ _ q10 u q8 (Tropic.Mag.rootMark q5 (Tropic.Step.two q5)) :); have q16 := (Tropic.Mag.forceOut _ _ _ (Tropic.Step.two q5) _ _ q11 _ _ q14 q1 q7 _
                                      (Tropic.Mag.plus _ _ _ _ q12 _ q13) q15 :); (Tropic.Mag.finish _ _ q16 :)
                                    exact Classical.byContradiction q17))

theorem mono (x : Budget I R) (h : R ≼ S) : Budget I S := by
  obtain ⟨_,b,u⟩ := x; exact ⟨_,b,by (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                      let q5 := Tropic.Step.two q4
                                      have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => S) (Tropic.fork q4 1 (fun h => hnatCast qi1) fun h => R) }) 0 S 7 rfl rfl
                                      have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => S) (Tropic.fork q4 1 (fun h => hnatCast qi1) fun h => R) }) 1 (hnatCast qi1) 7 rfl rfl
                                      have q10 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => S) (Tropic.fork q4 1 (fun h => hnatCast qi1) fun h => R) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                      have q12 := fun (q1 : ¬Grow 2 (hnatCast qi1) S) => have q6 := (Tropic.Step.cmp_link q4 q5 (hnatCast qi1) R u (Tropic.Step.cmp_z q4 q5 (hnatCast qi1) S q1) :); have q9 := (Tropic.Mag.plus _ _ _ _
                                        (@Tropic.Mag.weak q4 _ q5 q5 R _ (@Tropic.spot_intro q4 _ 2 R 7 rfl rfl) S _ q7 h q6 (@Tropic.Mag.rootMark q4 q5)) _ (@Tropic.Mag.weak q4 _ q5 q5 _ _ q8 R _ (@Tropic.spot_intro q4 _ 2 R 7 rfl rfl) u
                                        (Tropic.Step.cmp_z q4 q5 (hnatCast qi1) S q1) (@Tropic.Mag.rootMark q4 q5)) :); have q11 := (Tropic.Mag.forceOut _ _ _ q5 _ _ q7 _ _ q8 q1 (Tropic.Step.cmp_link q4 q5 R S h q6) _ q9 q10 :);
                                        (Tropic.Mag.finish _ _ q11 :)
                                      exact Classical.byContradiction q12)⟩

theorem prod (x : Budget I R) (y : Budget J R) : Budget (I ×ᵢ J) R := by
  obtain ⟨_,b,u⟩ := x; obtain ⟨_,c,v⟩ := y
  exact ⟨_,b.prod c,by rw [hnatCast_add]; (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1 qi2
                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           let q3 : (Hy ℝ) := hnatCast qi1 + hnatCast qi2
                                           have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                           let q7 := Tropic.Step.two q6
                                           have q8 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => R) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast qi2) fun h => hnatCast qi1) }) 3
                                             (hnatCast qi1) 7 rfl rfl
                                           have q9 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => R) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast qi2) fun h => hnatCast qi1) }) 2
                                             (hnatCast qi2) 7 rfl rfl
                                           have q10 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => R) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast qi2) fun h => hnatCast qi1) }) 1 q3 7 rfl rfl
                                           have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (@Eq.refl (Hy ℝ) q3)
                                           have q12 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                           have q23 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => R) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast qi2) fun h => hnatCast qi1) }) 0 R 7 rfl rfl
                                           have q25 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => R) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast qi2) fun h => hnatCast qi1) }) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                           have q27 := fun (q1 : ¬Grow 2 q3 R) => have q17 := (fun (q13 : Tropic.Cmp q6 q7 q3 (hnatCast qi1)) => have q14 := (Tropic.Step.cmp_link _ _ _ _ q13 (Tropic.Step.cmp_z q6 q7 q3 R q1) :);
                                             have q15 := (Tropic.Step.cmp_link q6 q7 (hnatCast qi1) R u q14 :); have q16 := (Tropic.Mag.forceOut _ _ _ q7 _ _ (@Tropic.spot_intro q6 _ 0 R 7 rfl rfl) _ _ q10 q1 q15 _
                                             (@Tropic.Mag.plus q6 _ q7 _ (@Tropic.Mag.weak q6 _ q7 q7 _ _ q8 R _ (@Tropic.spot_intro q6 _ 0 R 7 rfl rfl) u q14 (@Tropic.Mag.rootMark q6 q7)) _ (@Tropic.Mag.weak q6 _ q7 q7 q3 _ q10 _ _ q8 q13
                                             (Tropic.Step.cmp_z q6 q7 q3 R q1) (@Tropic.Mag.rootMark q6 q7))) (@Tropic.checked q6 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q16 :) :); have q20 := (fun (q4 : ¬Tropic.Cmp q6 q7 q3
                                             (hnatCast qi2)) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q8 q17) (Tropic.Pack.spot (Nat.pow 7 2))
                                             (Tropic.Lin.ofSmall _ _ false _ false _ _ q9 q4) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q12 _ q18) 0
                                             (@Tropic.checked q6 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q6 q7 q3 R q1) :) :); have q21 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) (Tropic.Step.cmp_z q6 q7 q3 R q1) :);
                                             have q22 := (Tropic.Step.cmp_link q6 q7 (hnatCast qi2) R v q21 :); have q24 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q7 q7 _ _ q9 R _ q23 v q21 (@Tropic.Mag.rootMark q6 q7)) _
                                             (@Tropic.Mag.weak q6 _ q7 q7 q3 _ q10 _ _ q9 (Classical.byContradiction q20) (Tropic.Step.cmp_z q6 q7 q3 R q1) (@Tropic.Mag.rootMark q6 q7)) :);
                                             have q26 := (Tropic.Mag.forceOut _ _ _ q7 _ _ q23 _ _ q10 q1 q22 _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                           exact Classical.byContradiction q27)⟩

theorem deck (x : Budget I R) (h : R * m ≼ S) : Budget (Deck m I) S := by
  obtain ⟨_,b,u⟩ := x
  exact ⟨_,b.deck _,by rw [hnatCast_mul]; (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1
                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           let q3 : (Hy ℝ) := hnatCast qi1 * hnatCast m
                                           have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                           let q8 := Tropic.Step.two q6
                                           have q14 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => S) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast qi1)) (Tropic.fork q6 3 (fun h =>
                                             hnatCast m) (Tropic.fork q6 4 (fun h => R) fun h => R * hnatCast m)) }) 4 R 13 rfl rfl
                                           have q15 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => S) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast qi1)) (Tropic.fork q6 3 (fun h =>
                                             hnatCast m) (Tropic.fork q6 4 (fun h => R) fun h => R * hnatCast m)) }) 3 (hnatCast m) 13 rfl rfl
                                           have q16 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => S) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast qi1)) (Tropic.fork q6 3 (fun h =>
                                             hnatCast m) (Tropic.fork q6 4 (fun h => R) fun h => R * hnatCast m)) }) 5 (R * hnatCast m) 13 rfl rfl
                                           have q21 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => S) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast qi1)) (Tropic.fork q6 3 (fun h =>
                                             hnatCast m) (Tropic.fork q6 4 (fun h => R) fun h => R * hnatCast m)) }) 0 S 13 rfl rfl
                                           have q22 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => S) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast qi1)) (Tropic.fork q6 3 (fun h =>
                                             hnatCast m) (Tropic.fork q6 4 (fun h => R) fun h => R * hnatCast m)) }) 1 q3 13 rfl rfl
                                           have q23 := Tropic.checked q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => S) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast qi1)) (Tropic.fork q6 3 (fun h => hnatCast m)
                                             (Tropic.fork q6 4 (fun h => R) fun h => R * hnatCast m)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))
                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))))
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
                                           have q25 := fun (q1 : ¬Grow 2 q3 S) => have q9 := (fun (q4 : Tropic.Good q6 false false (hnatCast qi1)) => have q7 := (Tropic.Step.prod_left q6 (hnatCast qi1) (hnatCast m) q3 rfl q4 :);
                                             (Tropic.Step.cmp_z q6 q8 q3 S q1 q7 :) :); have q12 := (fun (q10 : Tropic.Good q6 false false (hnatCast m)) => have q11 := (Tropic.Step.prod_right q6 (hnatCast qi1) (hnatCast m) q3 rfl q10 :);
                                             (Tropic.Step.cmp_z q6 q8 q3 S q1 q11 :) :); have q13 := (Tropic.Step.prod_nz q6 R (hnatCast m) (R * hnatCast m) rfl (Tropic.Step.cmp_link q6 q8 (hnatCast qi1) R u q9) q12 :);
                                             have q17 := (Tropic.Mag.ofMul _ _ _ _ q14 _ _ q15 _ _ q16 (@Eq.refl (Hy ℝ) (R * hnatCast m)) q13 :); have q18 := (Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q17) :);
                                             have q19 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q8 _ (@Tropic.Mag.ofMul q6 _ _ _ (@Tropic.spot_intro q6 _ 2 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 3 _ 13 rfl rfl) q3 _
                                             (@Tropic.spot_intro q6 _ 1 q3 13 rfl rfl) rfl (@Tropic.Step.cmp_z q6 q8 q3 S q1))) _ q18 :); have q20 := (Tropic.Mag.plus _ _ _ _ q19 _ (@Tropic.Mag.plus q6 _ q8 _
                                             (@Tropic.Mag.weak q6 _ q8 q8 _ _ q16 S _ (@Tropic.spot_intro q6 _ 0 S 13 rfl rfl) h q13 (@Tropic.Mag.rootMark q6 q8)) _ (@Tropic.Mag.weak q6 _ q8 q8 _ _
                                             (@Tropic.spot_intro q6 _ 2 _ 13 rfl rfl) R _ q14 u q9 (@Tropic.Mag.rootMark q6 q8))) :); have q24 := (Tropic.Mag.forceOut _ _ _ q8 _ _ q21 _ _ q22 q1
                                             (Tropic.Step.cmp_link _ q8 _ S h q13) _ q20 q23 :); (Tropic.Mag.finish _ _ q24 :)
                                           exact Classical.byContradiction q25)⟩

theorem bit (h : 1 ≼ R) : Budget Bit R :=
  ⟨_,Bits.bit,by (set_option backward.isDefEq.respectTransparency false in
                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let q3 : (Hy ℝ) := hnatCast 1
                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                  let q7 := Tropic.Step.one q6
                  have q9 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q10 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                  have q11 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                  have q12 := Tropic.X.NF.scale q6 q7 q3 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩)
                    (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) 0 1 0 0 rfl (Tropic.Op.aliasEq q6 q3 q7 Cash.NSARules.nat_one) (Tropic.X.NF.one q6) q11
                  have q13 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  let q16 := Tropic.Step.two q6
                  have q22 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => R) (Tropic.fork q6 1 (fun h => q3) fun h => q7) }) 1 q3 7 rfl rfl
                  have q23 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => R) (Tropic.fork q6 1 (fun h => q3) fun h => q7) }) 2 q7 7 rfl rfl
                  have q26 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => R) (Tropic.fork q6 1 (fun h => q3) fun h => q7) }) 0 R 7 rfl rfl
                  have q27 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => R) (Tropic.fork q6 1 (fun h => q3) fun h => q7) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                  have q29 := fun (q1 : ¬Grow 2 q3 R) => have q17 := (fun (q4 : Tropic.Good q6 false false q7) => have q8 := (Tropic.X.D.good _ _ q3 _ q7 _ (Tropic.X.NF.one q6) (Tropic.Step.of_zero _ _ true q4) :);
                    have q14 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q8 q9) q12 q13 :); have q15 := (Tropic.Step.sign_zero q6 q3 (trop_hnatCast 1) q14 :); (Tropic.Step.cmp_z q6 q16 q3 R q1 q15 :) :); have q21 := (fun
                    (q18 : ¬Tropic.Cmp q6 q16 q3 q7) => have q19 := (Tropic.X.D.small _ false _ false q7 _ (Tropic.X.NF.one q6) q18 :); (Tropic.Step.cmp_z q6 q16 q3 R q1 (Tropic.X.D.donePos _ _ _ _ q19 q12) :) :);
                    have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q23 (Classical.byContradiction q21) (Tropic.Step.cmp_z q6 q16 q3 R q1) (Tropic.Mag.rootMark q6 q16) :); have q25 := (Tropic.Mag.plus _ _ _ _
                    (@Tropic.Mag.weak q6 _ q16 q16 q7 _ (@Tropic.spot_intro q6 _ 2 q7 7 rfl rfl) R _ (@Tropic.spot_intro q6 _ 0 R 7 rfl rfl) h q17 (@Tropic.Mag.rootMark q6 q16)) _ q24 :);
                    have q28 := (Tropic.Mag.forceOut _ _ _ q16 _ _ q26 _ _ q22 q1 (Tropic.Step.cmp_link _ q16 q7 R h q17) _ q25 q27 :); (Tropic.Mag.finish _ _ q28 :)
                  exact Classical.byContradiction q29)⟩

end Budget

variable {c : Clock G}
abbrev Slim (c : Clock G) (I : Obj.{0}) := Budget I ((c.q : ℝˢ)^4)
abbrev Tiny (c : Clock G) (I : Obj.{0}) := Budget I (c.q : ℝˢ)

theorem slim_of (x : Budget I R) (h : R ≼ (c.q:ℝˢ)^4) : Slim c I := x.mono h

theorem Tiny.slim (x : Tiny c I) : Slim c I := x.mono (by (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                           have q7 := fun (q3 : (Tropic.Good q5 false false (hnatCast (Clock.q c) ^ 4) :)) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c)))
                                                             (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ _ 3 rfl) q3)
                                                           let q8 := Tropic.Step.two q5
                                                           have q9 := Tropic.spot_intro q5 (({ base := 17, env := Tropic.fork q5 0 (fun h => hnatCast (Clock.q c) ^ 4) (Tropic.fork q5 1 (fun h => hnatCast (Clock.q c)) fun h =>
                                                             Tropic.Step.one q5) } : (Tropic.Basis q5)) :) 2 (Tropic.Step.one q5) 17 rfl rfl
                                                           have q10 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.ofOne _ _ _ q9)
                                                           have q11 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (hnatCast (Clock.q c)) (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                                                           have q12 := Tropic.spot_intro q5 (({ base := 17, env := Tropic.fork q5 0 (fun h => hnatCast (Clock.q c) ^ 4) (Tropic.fork q5 1 (fun h => hnatCast (Clock.q c)) fun h =>
                                                             Tropic.Step.one q5) } : (Tropic.Basis q5)) :) 1 (hnatCast (Clock.q c)) 17 rfl rfl
                                                           have q13 := Tropic.spot_intro q5 (({ base := 17, env := Tropic.fork q5 0 (fun h => hnatCast (Clock.q c) ^ 4) (Tropic.fork q5 1 (fun h => hnatCast (Clock.q c)) fun h =>
                                                             Tropic.Step.one q5) } : (Tropic.Basis q5)) :) 0 ((hnatCast (Clock.q c) ^ 4 : (Obj.El (fixed ℝ))) :) 17 rfl rfl
                                                           have q14 := @Eq.refl (Obj.El (fixed ℝ)) ((hnatCast (Clock.q c) ^ 4 : (Obj.El (fixed ℝ))) :)
                                                           have q15 := Tropic.Mag.ofPow _ _ _ _ q12 _ _ q13 _ q14 (Tropic.Step.cmp_z _ _ _ _ q11)
                                                           have q16 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q15)
                                                           have q19 := fun (q17 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q17)
                                                           have q20 := Tropic.Mag.strong _ _ q8 _ _ _ q9 _ _ q12 q11 q19
                                                           have q21 := Tropic.Mag.plus _ _ _ _ q16 _ (Tropic.Mag.times _ _ _ _ q20 3)
                                                           have q22 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q10 3) _ q21
                                                           have q23 := Tropic.checked q5 (({ base := 17, env := Tropic.fork q5 0 (fun h => hnatCast (Clock.q c) ^ 4) (Tropic.fork q5 1 (fun h => hnatCast (Clock.q c)) fun h =>
                                                             Tropic.Step.one q5) } : (Tropic.Basis q5)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))
                                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 2)) 3) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                             (Nat.pow 17 1)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 17 2)))) 3)))) 17 rfl rfl
                                                           have q25 := fun (q1 : ¬Grow (OfNat.ofNat (nat_lit 2)) (hnatCast (Clock.q c)) (HPow.hPow (α := Hy ℝ) (hnatCast (Clock.q c)) (OfNat.ofNat (nat_lit 4)))) =>
                                                             have q24 := (Tropic.Mag.forceOut _ _ _ q8 _ _ q13 _ _ q12 q1 q7 _ q22 q23 :); (Tropic.Mag.finish _ _ q24 :)
                                                           exact Classical.byContradiction q25))

theorem Slim.testable (x : Slim c I) : Testable I := x.test c (by (set_option backward.isDefEq.respectTransparency false in
                                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                   have q7 := fun (q3 : (Tropic.Good q5 false false (hnatCast (Clock.q c) ^ 10) :)) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                     (@Clock.q_trigger G c))) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ _ 9 rfl) q3)
                                                                   let q8 := Tropic.Step.two q5
                                                                   have q9 := Tropic.spot_intro q5 (({ base := 37, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast (Clock.q c) ^ 10) fun h => hnatCast (Clock.q c) ^ 4)
                                                                                                         (Tropic.fork q5 2 (fun h => Tropic.Step.one q5) fun h => hnatCast (Clock.q c)) } : (Tropic.Basis q5)) :) 2
                                                                     (Tropic.Step.one q5) 37 rfl rfl
                                                                   have q10 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.ofOne _ _ _ q9)
                                                                   have q11 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (hnatCast (Clock.q c)) (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                                                                   have q12 := Tropic.spot_intro q5 (({ base := 37, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast (Clock.q c) ^ 10) fun h => hnatCast (Clock.q c) ^ 4)
                                                                                                          (Tropic.fork q5 2 (fun h => Tropic.Step.one q5) fun h => hnatCast (Clock.q c)) } : (Tropic.Basis q5)) :) 3 (hnatCast
                                                                     (Clock.q c)) 37 rfl rfl
                                                                   have q13 := Tropic.spot_intro q5 (({ base := 37, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast (Clock.q c) ^ 10) fun h => hnatCast (Clock.q c) ^ 4)
                                                                                                          (Tropic.fork q5 2 (fun h => Tropic.Step.one q5) fun h => hnatCast (Clock.q c)) } : (Tropic.Basis q5)) :) 1 ((hnatCast
                                                                     (Clock.q c) ^ 4 : (Obj.El (fixed ℝ))) :) 37 rfl rfl
                                                                   have q14 := @Eq.refl (Obj.El (fixed ℝ)) ((hnatCast (Clock.q c) ^ 4 : (Obj.El (fixed ℝ))) :)
                                                                   have q15 := Tropic.Mag.ofPow _ _ _ _ q12 _ _ q13 _ q14 (Tropic.Step.cmp_z _ _ _ _ q11)
                                                                   have q16 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q10 6) _ (Tropic.Mag.ofUnit _ _ q8 _ q15)
                                                                   have q17 := Tropic.Mag.ofUnit _ _ q8 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofPow q5 _ _ _ q12 _ _ (@Tropic.spot_intro q5 _ 0 _ 37 rfl rfl) 10 rfl
                                                                     (Tropic.Step.cmp_z _ _ _ _ q11)))
                                                                   have q20 := fun (q18 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q18)
                                                                   have q21 := Tropic.Mag.strong _ _ q8 _ _ _ q9 _ _ q12 q11 q20
                                                                   have q22 := Tropic.Mag.plus _ _ _ _ q17 _ (Tropic.Mag.times _ _ _ _ q21 6)
                                                                   have q23 := Tropic.spot_intro q5 (({ base := 37, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast (Clock.q c) ^ 10) fun h => hnatCast (Clock.q c) ^ 4)
                                                                                                          (Tropic.fork q5 2 (fun h => Tropic.Step.one q5) fun h => hnatCast (Clock.q c)) } : (Tropic.Basis q5)) :) 0 ((hnatCast
                                                                     (Clock.q c) ^ 10 : (Obj.El (fixed ℝ))) :) 37 rfl rfl
                                                                   have q24 := Tropic.checked q5 (({ base := 37, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => hnatCast (Clock.q c) ^ 10) fun h => hnatCast (Clock.q c) ^ 4)
                                                                                                       (Tropic.fork q5 2 (fun h => Tropic.Step.one q5) fun h => hnatCast (Clock.q c)) } : (Tropic.Basis q5)) :) (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                     (Tropic.Pack.spot (Nat.pow 37 2)) 6) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 3)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 3)) 10) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))))
                                                                     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) 6)))) 37 rfl rfl
                                                                   have q26 := fun (q1 : (@Not (@Grow (Obj.El (fixed ℝ)) _ _ 2 (hnatCast (Clock.q c) ^ 4) (hnatCast (Clock.q c) ^ 10)) :)) =>
                                                                     have q25 := (Tropic.Mag.forceOut _ _ _ q8 _ _ q23 _ _ q13 q1 q7 _ (Tropic.Mag.plus _ _ _ _ q16 _ q22) q24 :); (Tropic.Mag.finish _ _ q25 :)
                                                                   exact Classical.byContradiction q26))
theorem Tiny.testable (x : Tiny c I) : Testable I := x.test c (by (set_option backward.isDefEq.respectTransparency false in
                                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                   have q7 := fun (q3 : (Tropic.Good q5 false false (hnatCast (Clock.q c) ^ 10) :)) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                     (@Clock.q_trigger G c))) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ _ 9 rfl) q3)
                                                                   let q8 := Tropic.Step.two q5
                                                                   have q9 := Tropic.spot_intro q5 (({ base := 41, env := Tropic.fork q5 0 (fun h => hnatCast (Clock.q c) ^ 10) (Tropic.fork q5 1 (fun h => hnatCast (Clock.q c)) fun h =>
                                                                     Tropic.Step.one q5) } : (Tropic.Basis q5)) :) 2 (Tropic.Step.one q5) 41 rfl rfl
                                                                   have q10 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.ofOne _ _ _ q9)
                                                                   have q11 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (hnatCast (Clock.q c)) (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                                                                   have q12 := Tropic.spot_intro q5 (({ base := 41, env := Tropic.fork q5 0 (fun h => hnatCast (Clock.q c) ^ 10) (Tropic.fork q5 1 (fun h => hnatCast (Clock.q c)) fun h =>
                                                                     Tropic.Step.one q5) } : (Tropic.Basis q5)) :) 1 (hnatCast (Clock.q c)) 41 rfl rfl
                                                                   have q13 := Tropic.spot_intro q5 (({ base := 41, env := Tropic.fork q5 0 (fun h => hnatCast (Clock.q c) ^ 10) (Tropic.fork q5 1 (fun h => hnatCast (Clock.q c)) fun h =>
                                                                     Tropic.Step.one q5) } : (Tropic.Basis q5)) :) 0 ((hnatCast (Clock.q c) ^ 10 : (Obj.El (fixed ℝ))) :) 41 rfl rfl
                                                                   have q14 := @Eq.refl (Obj.El (fixed ℝ)) ((hnatCast (Clock.q c) ^ 10 : (Obj.El (fixed ℝ))) :)
                                                                   have q15 := Tropic.Mag.ofPow _ _ _ _ q12 _ _ q13 _ q14 (Tropic.Step.cmp_z _ _ _ _ q11)
                                                                   have q16 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q15)
                                                                   have q19 := fun (q17 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q17)
                                                                   have q20 := Tropic.Mag.strong _ _ q8 _ _ _ q9 _ _ q12 q11 q19
                                                                   have q21 := Tropic.Mag.plus _ _ _ _ q16 _ (Tropic.Mag.times _ _ _ _ q20 9)
                                                                   have q22 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q10 9) _ q21
                                                                   have q23 := Tropic.checked q5 (({ base := 41, env := Tropic.fork q5 0 (fun h => hnatCast (Clock.q c) ^ 10) (Tropic.fork q5 1 (fun h => hnatCast (Clock.q c)) fun h =>
                                                                     Tropic.Step.one q5) } : (Tropic.Basis q5)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 2)) 9) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                     (Nat.pow 41 1)) 10) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 41 2)))) 9)))) 41 rfl rfl
                                                                   have q25 := fun (q1 : ¬Grow (OfNat.ofNat (nat_lit 2)) (hnatCast (Clock.q c)) (HPow.hPow (α := Hy ℝ) (hnatCast (Clock.q c)) (OfNat.ofNat (nat_lit 10)))) =>
                                                                     have q24 := (Tropic.Mag.forceOut _ _ _ q8 _ _ q13 _ _ q12 q1 q7 _ q22 q23 :); (Tropic.Mag.finish _ _ q24 :)
                                                                   exact Classical.byContradiction q25))

theorem deck_test (x : Slim c I) (h : (n : ℝˢ) ≼ (c.q : ℝˢ)^6) :
    Testable (Deck n I) :=
  (x.deck (S := (c.q : ℝˢ)^10) (by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    let q3 : (Obj.El (fixed ℝ)) := hnatCast (Clock.q c) ^ 4 * hnatCast n
                                    let q4 : (Obj.El (fixed ℝ)) := hnatCast (Clock.q c) ^ 10
                                    have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                    have q9 := fun (q5 : Tropic.Good q7 false false q4) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))) (@Iff.mp _ _
                                      (@Tropic.Step.pow_zero_link q7 _ q4 9 rfl) q5)
                                    let q10 := Tropic.Step.two q7
                                    have q11 := @Iff.mp _ (¬Tropic.Cmp q7 q10 (hnatCast (Clock.q c)) (Tropic.Step.one q7)) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                                    have q12 := Tropic.spot_intro q7 (({ base := 31, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q4) (Tropic.fork q7 1 (fun h => q3) fun h => hnatCast (Clock.q c))) (Tropic.fork q7 3 (fun h =>
                                      hnatCast (Clock.q c) ^ 4) (Tropic.fork q7 4 (fun h => hnatCast n) fun h => hnatCast (Clock.q c) ^ 6)) } : (Tropic.Basis q7)) :) 2 (hnatCast (Clock.q c)) 31 rfl rfl
                                    have q13 := Tropic.spot_intro q7 (({ base := 31, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q4) (Tropic.fork q7 1 (fun h => q3) fun h => hnatCast (Clock.q c))) (Tropic.fork q7 3 (fun h =>
                                      hnatCast (Clock.q c) ^ 4) (Tropic.fork q7 4 (fun h => hnatCast n) fun h => hnatCast (Clock.q c) ^ 6)) } : (Tropic.Basis q7)) :) 3 ((hnatCast (Clock.q c) ^ 4 : (Obj.El (fixed ℝ))) :) 31 rfl rfl
                                    have q14 := @Eq.refl (Obj.El (fixed ℝ)) ((hnatCast (Clock.q c) ^ 4 : (Obj.El (fixed ℝ))) :)
                                    have q15 := Tropic.Mag.ofPow _ _ _ _ q12 _ _ q13 _ q14 (Tropic.Step.cmp_z _ _ _ _ q11)
                                    have q17 := Tropic.Mag.ofUnit _ _ q10 _ (@Tropic.Mag.negUnit q7 _ _ (@Tropic.Mag.ofPow q7 _ _ _ q12 q4 _ (@Tropic.spot_intro q7 _ 0 q4 31 rfl rfl) 10 rfl (Tropic.Step.cmp_z _ _ _ _ q11)))
                                    have q21 := Tropic.spot_intro q7 (({ base := 31, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q4) (Tropic.fork q7 1 (fun h => q3) fun h => hnatCast (Clock.q c))) (Tropic.fork q7 3 (fun h =>
                                      hnatCast (Clock.q c) ^ 4) (Tropic.fork q7 4 (fun h => hnatCast n) fun h => hnatCast (Clock.q c) ^ 6)) } : (Tropic.Basis q7)) :) 4 (hnatCast n) 31 rfl rfl
                                    have q22 := Tropic.spot_intro q7 (({ base := 31, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q4) (Tropic.fork q7 1 (fun h => q3) fun h => hnatCast (Clock.q c))) (Tropic.fork q7 3 (fun h =>
                                      hnatCast (Clock.q c) ^ 4) (Tropic.fork q7 4 (fun h => hnatCast n) fun h => hnatCast (Clock.q c) ^ 6)) } : (Tropic.Basis q7)) :) 5 ((hnatCast (Clock.q c) ^ 6 : (Hy ℝ)) :) 31 rfl rfl
                                    have q26 := Tropic.spot_intro q7 (({ base := 31, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q4) (Tropic.fork q7 1 (fun h => q3) fun h => hnatCast (Clock.q c))) (Tropic.fork q7 3 (fun h =>
                                      hnatCast (Clock.q c) ^ 4) (Tropic.fork q7 4 (fun h => hnatCast n) fun h => hnatCast (Clock.q c) ^ 6)) } : (Tropic.Basis q7)) :) 0 q4 31 rfl rfl
                                    have q27 := Tropic.spot_intro q7 (({ base := 31, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q4) (Tropic.fork q7 1 (fun h => q3) fun h => hnatCast (Clock.q c))) (Tropic.fork q7 3 (fun h =>
                                      hnatCast (Clock.q c) ^ 4) (Tropic.fork q7 4 (fun h => hnatCast n) fun h => hnatCast (Clock.q c) ^ 6)) } : (Tropic.Basis q7)) :) 1 q3 31 rfl rfl
                                    have q28 := Tropic.checked q7 (({ base := 31, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q4) (Tropic.fork q7 1 (fun h => q3) fun h => hnatCast (Clock.q c))) (Tropic.fork q7 3 (fun h => hnatCast
                                      (Clock.q c) ^ 4) (Tropic.fork q7 4 (fun h => hnatCast n) fun h => hnatCast (Clock.q c) ^ 6)) } : (Tropic.Basis q7)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 2)) 4) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 31 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))))) (Tropic.Pack.plus
                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 2)) 10) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                      (Tropic.Pack.spot (Nat.pow 31 2)) 6) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 31 4)))))))) 31 rfl rfl
                                    have q30 := fun (q1 : ¬Grow 2 q3 q4) => have q16 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q15) _ (@Tropic.Mag.ofUnit q7 _ q10 _ (@Tropic.Mag.ofMul q7 _ _ _ q13 _ _
                                      (@Tropic.spot_intro q7 _ 4 _ 31 rfl rfl) q3 _ (@Tropic.spot_intro q7 _ 1 q3 31 rfl rfl) rfl (@Tropic.Step.cmp_z q7 q10 q3 q4 q1))) :); have q20 := (fun (q18 : Tropic.Good q7 false false (hnatCast n)) =>
                                      have q19 := (Tropic.Step.prod_right q7 ((hnatCast (Clock.q c) ^ 4 : (Obj.El (fixed ℝ))) :) (hnatCast n) q3 rfl q18 :); (Tropic.Step.cmp_z q7 q10 q3 q4 q1 q19 :) :);
                                      have q23 := (Tropic.Mag.weak _ _ _ q10 _ _ q21 _ _ q22 h q20 (Tropic.Mag.rootMark q7 q10) :); have q24 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q10 _ (@Tropic.Mag.ofPow q7 _ _ _ q12 _ _
                                      (@Tropic.spot_intro q7 _ 5 _ 31 rfl rfl) 6 rfl (Tropic.Step.cmp_z _ _ _ _ q11))) _ q23 :); have q25 := (Tropic.Mag.plus _ _ _ _ q16 _ (Tropic.Mag.plus _ _ _ _ q17 _ q24) :);
                                      have q29 := (Tropic.Mag.forceOut _ _ _ q10 _ _ q26 _ _ q27 q1 q9 _ q25 q28 :); (Tropic.Mag.finish _ _ q29 :)
                                    exact Classical.byContradiction q30))).test c (by (set_option backward.isDefEq.respectTransparency false in
                                                                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                       let q3 : (Obj.El (fixed ℝ)) := hnatCast (Clock.q c) ^ 10
                                                                                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                       let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                       have q8 := fun (q4 : Tropic.Good q6 false false q3) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c)))
                                                                                         (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q3 9 rfl) q4)
                                                                                       have q9 := Tropic.spot_intro q6 ({ base := 3, env := fun h => q3 }) 0 q3 3 rfl rfl
                                                                                       have q10 := Tropic.Mag.zero q6 ({ base := 3, env := fun h => q3 }) (Tropic.Step.two q6)
                                                                                       have q11 := Tropic.checked q6 ({ base := 3, env := fun h => q3 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0)) (Tropic.Pack.swap
                                                                                         (Tropic.Pack.spot (Nat.pow 3 0)))) Tropic.Pack.zero) 3 rfl rfl
                                                                                       have q13 := fun (q1 : ¬Grow 2 q3 q3) => have q12 := (Tropic.Mag.forceOut _ _ _ (Tropic.Step.two q6) _ _ q9 _ _ q9 q1 q8 _ q10 q11 :);
                                                                                         (Tropic.Mag.finish _ _ q12 :)
                                                                                       exact Classical.byContradiction q13))

theorem tiny_of_poly (x : ∃ n, Bits I n) (y : (hcard I:ℝˢ) ≼ₐ[(c.q : ℝˢ)] 1) :
    Tiny c I := by
  obtain ⟨n,e⟩ := x
  refine ⟨n,e,?_⟩
  rw [e] at y
  by_contra h
  have hn : 1 ≺ (n:ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Tropic.Step.two q4
                              have q6 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (hnatCast (Clock.q c)) (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                              have q9 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (hnatCast n) (hnatCast (Clock.q c))) (@Iff.refl _) h
                              have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => hnatCast (Clock.q c)) (Tropic.fork q4 1 (fun h => hnatCast n) fun h => Tropic.Step.one q4) }) 1 (hnatCast n) 7 rfl rfl
                              have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => hnatCast (Clock.q c)) (Tropic.fork q4 1 (fun h => hnatCast n) fun h => Tropic.Step.one q4) }) 2 (Tropic.Step.one q4) 7 rfl rfl
                              have q14 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => hnatCast (Clock.q c)) (Tropic.fork q4 1 (fun h => hnatCast n) fun h => Tropic.Step.one q4) }) 0 (hnatCast (Clock.q c)) 7 rfl rfl
                              have q15 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => hnatCast (Clock.q c)) (Tropic.fork q4 1 (fun h => hnatCast n) fun h => Tropic.Step.one q4) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                              have q17 := fun (q1 : @Not (@Much (Hy ℝ) _ _ 2 1 (hnatCast n))) => have q8 := (fun (q7 : ¬Tropic.Cmp q4 q5 (hnatCast n) (Tropic.Step.one q4)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q7) :);
                                have q12 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q11 (Classical.byContradiction q8) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.rootMark q4 q5) :); have q13 := (Tropic.Mag.plus _ _ _ _ q12 _
                                (@Tropic.Mag.strong q4 _ q5 q5 _ _ q11 _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl) q6 (@Tropic.Step.cmp_link q4 q5 _ _ (Classical.byContradiction q8) (Tropic.Step.cmp_z _ _ _ _ q9))) :);
                                have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q10 q9 (Tropic.Step.cmp_z _ _ _ _ q6) _ q13 q15 :); (Tropic.Mag.finish _ _ q16 :)
                              exact Classical.byContradiction q17)
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 := Tropic.Step.one q3
   have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (hnatCast n) (hnatCast (2 ^ n)) q5 :) (@Iff.refl _) (two_fast _ hn)
   have q7 := Tropic.Step.cmp_link q3 (hnatCast (Clock.q c)) ((hnatCast (2 ^ n) : (Hy ℝ)) :) q5 y (Tropic.Step.cmp_z _ _ _ _ q6)
   let q9 := Tropic.Step.two q3
   have q10 := Tropic.spot_intro q3 (({ base := 9, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Step.cost q3 (hnatCast (Clock.q c))) (Tropic.fork q3 1 (fun h => hnatCast (Clock.q c)) fun h => hnatCast n)) (Tropic.fork q3 3
     (fun h => Tropic.Step.cost q3 (hnatCast n)) (Tropic.fork q3 4 (fun h => q5) fun h => hnatCast (2 ^ n))) } : (Tropic.Basis q3)) :) 4 q5 9 rfl rfl
   have q11 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q10)
   have q12 := @Iff.mp _ (¬Tropic.Cmp q3 q9 (hnatCast (Clock.q c)) q5) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
   have q13 := Tropic.Step.cmp_link _ q9 _ _ (Tropic.Step.cost_lb q3 (hnatCast (Clock.q c))) (Tropic.Step.cmp_z _ _ _ _ q12)
   have q17 := Tropic.spot_intro q3 (({ base := 9, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Step.cost q3 (hnatCast (Clock.q c))) (Tropic.fork q3 1 (fun h => hnatCast (Clock.q c)) fun h => hnatCast n)) (Tropic.fork q3 3
     (fun h => Tropic.Step.cost q3 (hnatCast n)) (Tropic.fork q3 4 (fun h => q5) fun h => hnatCast (2 ^ n))) } : (Tropic.Basis q3)) :) 0 (Tropic.Step.cost q3 (hnatCast (Clock.q c))) 9 rfl rfl
   have q20 := Tropic.spot_intro q3 (({ base := 9, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Step.cost q3 (hnatCast (Clock.q c))) (Tropic.fork q3 1 (fun h => hnatCast (Clock.q c)) fun h => hnatCast n)) (Tropic.fork q3 3
     (fun h => Tropic.Step.cost q3 (hnatCast n)) (Tropic.fork q3 4 (fun h => q5) fun h => hnatCast (2 ^ n))) } : (Tropic.Basis q3)) :) 1 (hnatCast (Clock.q c)) 9 rfl rfl
   have q21 := Tropic.checked q3 (({ base := 9, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Step.cost q3 (hnatCast (Clock.q c))) (Tropic.fork q3 1 (fun h => hnatCast (Clock.q c)) fun h => hnatCast n)) (Tropic.fork q3 3
     (fun h => Tropic.Step.cost q3 (hnatCast n)) (Tropic.fork q3 4 (fun h => q5) fun h => hnatCast (2 ^ n))) } : (Tropic.Basis q3)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9 1))))))) 9 rfl rfl
   have q23 := fun (q8 : Tropic.Cmp q3 q9 (Tropic.Step.cost q3 (hnatCast (Clock.q c))) q5) => have q14 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 9 rfl rfl) _ _ q10 q8 q13 (Tropic.Mag.rootMark q3 q9) :);
     have q15 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q9 _ q11) _ q14 :); have q16 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 9 rfl rfl) _ q15 (@Tropic.checked q3 _ _ 9 rfl rfl) :);
     have q18 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q17 q16) _ (@Tropic.Mag.weak q3 _ q9 q9 _ _ (@Tropic.spot_intro q3 _ 1 _ 9 rfl rfl) _ _ q17 (Tropic.Step.cost_lb q3 (hnatCast (Clock.q c)))
     (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.rootMark q3 q9)) :); have q19 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ q9 _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 4 q5 9 rfl rfl))) _ q18 :);
     have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q20 q12 q7 _ q19 q21 :); (Tropic.Mag.finish _ _ q22 :)
   have q24 := Tropic.Mag.weak _ _ _ q9 _ _ q17 _ _ q20 (Tropic.Step.cost_ub _ _ q23) q13 (Tropic.Mag.twoMark q3 (hnatCast n))
   have q25 := Tropic.Mag.plus _ _ _ _ q24 _ (@Tropic.Mag.strong q3 _ _ q9 _ _ q20 _ _ (@Tropic.spot_intro q3 _ 2 _ 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) (Tropic.Step.cmp_z _ _ _ _ q12))
   have q26 := Iff.refl (@Not (@Grow (Hy ℝ) _ _ 2 (hnatCast n) 1))
   have q27 := @Iff.mp _ (¬Tropic.Cmp q3 q9 (hnatCast n) q5) q26 hn
   have q28 := Tropic.spot_intro q3 (({ base := 9, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Step.cost q3 (hnatCast (Clock.q c))) (Tropic.fork q3 1 (fun h => hnatCast (Clock.q c)) fun h => hnatCast n)) (Tropic.fork q3 3
     (fun h => Tropic.Step.cost q3 (hnatCast n)) (Tropic.fork q3 4 (fun h => q5) fun h => hnatCast (2 ^ n))) } : (Tropic.Basis q3)) :) 2 (hnatCast n) 9 rfl rfl
   have q29 := Tropic.spot_intro q3 (({ base := 9, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Step.cost q3 (hnatCast (Clock.q c))) (Tropic.fork q3 1 (fun h => hnatCast (Clock.q c)) fun h => hnatCast n)) (Tropic.fork q3 3
     (fun h => Tropic.Step.cost q3 (hnatCast n)) (Tropic.fork q3 4 (fun h => q5) fun h => hnatCast (2 ^ n))) } : (Tropic.Basis q3)) :) 3 (Tropic.Step.cost q3 (hnatCast n)) 9 rfl rfl
   have q30 := Tropic.Mag.weak _ _ _ q9 _ _ q28 _ _ q29 (Tropic.Step.cost_lb q3 (hnatCast n)) (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.twoMark q3 (hnatCast n))
   have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 9 rfl rfl) (@Tropic.Mag.rootMark q3 _)) _ q30
   have q32 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 9 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q25 _ q31) (@Tropic.checked q3 _ _ 9 rfl rfl)
   have q33 := Tropic.spot_intro q3 (({ base := 9, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Step.cost q3 (hnatCast (Clock.q c))) (Tropic.fork q3 1 (fun h => hnatCast (Clock.q c)) fun h => hnatCast n)) (Tropic.fork q3 3
     (fun h => Tropic.Step.cost q3 (hnatCast n)) (Tropic.fork q3 4 (fun h => q5) fun h => hnatCast (2 ^ n))) } : (Tropic.Basis q3)) :) 5 ((hnatCast (2 ^ n) : (Hy ℝ)) :) 9 rfl rfl
   have q34 := Tropic.Mag.weak _ _ _ _ _ _ q33 _ _ q10 y (Tropic.Step.cmp_z _ _ _ _ q6) q32
   have q35 := Tropic.checked q3 (({ base := 9, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Step.cost q3 (hnatCast (Clock.q c))) (Tropic.fork q3 1 (fun h => hnatCast (Clock.q c)) fun h => hnatCast n)) (Tropic.fork q3 3
     (fun h => Tropic.Step.cost q3 (hnatCast n)) (Tropic.fork q3 4 (fun h => q5) fun h => hnatCast (2 ^ n))) } : (Tropic.Basis q3)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) 9 rfl rfl
   have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q33 q6 q7 _ q34 q35
   exact Classical.byContradiction (fun (q1 : ¬False) => Tropic.Mag.finish _ _ q36))

variable (c)
theorem tiny_bit : Tiny c Bit := Budget.bit (by (set_option backward.isDefEq.respectTransparency false in
                                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                 let q5 := Tropic.Step.two q4
                                                 have q6 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (hnatCast (Clock.q c)) (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                                                 have q7 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => hnatCast (Clock.q c)) fun h => Tropic.Step.one q4 }) 0 (hnatCast (Clock.q c)) 5 rfl rfl
                                                 have q8 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => hnatCast (Clock.q c)) fun h => Tropic.Step.one q4 }) 1 (Tropic.Step.one q4) 5 rfl rfl
                                                 have q10 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => hnatCast (Clock.q c)) fun h => Tropic.Step.one q4 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                 have q12 := fun (q1 : @Not (@Grow (Obj.El (fixed ℝ)) _ _ 2 1 (hnatCast (Clock.q c)))) => have q9 := (Tropic.Step.cmp_z q4 q5 (Tropic.Step.one q4) (hnatCast (Clock.q c)) q1 :);
                                                   have q11 := (Tropic.Mag.forceOut _ _ _ q5 _ _ q7 _ _ q8 q1 (Tropic.Step.cmp_z _ _ _ _ q6) _ (Tropic.Mag.strong _ _ q5 _ _ _ q8 _ _ q7 q6 q9) q10 :); (Tropic.Mag.finish _ _ q11 :)
                                                 exact Classical.byContradiction q12))
theorem tiny_q : Tiny c (HFin c.q) := ⟨_,Bits.fin _,by (set_option backward.isDefEq.respectTransparency false in
                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                        have q7 := fun (q3 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                        let q8 := Tropic.Step.two q5
                                                        have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (hnatCast (Clock.q c)) (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                                                        have q10 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hnatCast (Clock.q c)) (Tropic.fork q5 2 (fun h =>
                                                          hnatCast c.L) fun h => Tropic.Step.cost q5 (hnatCast c.L)) }) 1 (hnatCast (Clock.q c)) 9 rfl rfl
                                                        have q11 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hnatCast (Clock.q c)) (Tropic.fork q5 2 (fun h =>
                                                          hnatCast c.L) fun h => Tropic.Step.cost q5 (hnatCast c.L)) }) 2 (hnatCast c.L) 9 rfl rfl
                                                        have q14 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (hnatCast c.L) (Tropic.Step.one q5)) (@Iff.refl _) (@And.left _ _ (@Clock.L_trigger G c))
                                                        have q15 := Tropic.Mag.weak _ _ _ q8 _ _ q11 _ _ (@Tropic.spot_intro q5 _ 3 _ 9 rfl rfl) (Tropic.Step.cost_lb q5 (hnatCast c.L)) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.twoMark q5
                                                          (hnatCast c.L))
                                                        have q16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 3 _ 9 rfl rfl) (@Tropic.Mag.rootMark q5 _)) _ q15
                                                        have q17 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hnatCast (Clock.q c)) (Tropic.fork q5 2 (fun h =>
                                                          hnatCast c.L) fun h => Tropic.Step.cost q5 (hnatCast c.L)) }) 0 (Tropic.Step.one q5) 9 rfl rfl
                                                        have q18 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast c.L) (hnatCast (Clock.q c)) (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Clock.L_trigger G c))
                                                        have q19 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => hnatCast (Clock.q c)) (Tropic.fork q5 2 (fun h =>
                                                          hnatCast c.L) fun h => Tropic.Step.cost q5 (hnatCast c.L)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 9 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 9 2))))))) 9 rfl rfl
                                                        have q21 := fun (q1 : @Not (@Grow (Hy ℝ) _ _ 2 (hnatCast c.L) (hnatCast (Clock.q c)))) => have q12 := (Tropic.Mag.strong _ _ (hnatCast c.L) q8 _ _ q10 _ _ q11 q1
                                                          (Tropic.Step.cmp_z _ _ _ _ q9) :); have q13 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 _ 9 rfl rfl))) _ q12 :);
                                                          have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q10 q18 q7 _ (Tropic.Mag.plus _ _ _ _ q13 _ q16) q19 :); (Tropic.Mag.finish _ _ q20 :)
                                                        exact Classical.byContradiction q21)⟩
theorem tiny_N : Tiny c (HFin c.N) := ⟨_,Bits.fin _,by (set_option backward.isDefEq.respectTransparency false in
                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        let q3 : (Hy ℝ) := hnatCast (c.L * c.g ^ 3)
                                                        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                        let q7 := Tropic.Step.two q6
                                                        let q8 := Tropic.Step.one q6
                                                        have q10 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                        have q11 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q10 rfl
                                                        have q12 := Tropic.X.NF.scale q6 q8 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (@Cash.Proof.leaf (Hy ℝ)
                                                          (Tropic.X.NF.setup q6) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) 0 2 1 0 rfl (Tropic.Op.castRow q6 2) (Tropic.X.NF.one q6) q11
                                                        have q15 := fun (q4 : ¬Tropic.Cmp q6 q7 2 q8) => have q9 := (Tropic.X.D.small _ false _ false q8 _ (Tropic.X.NF.one q6) q4 :); have q13 := (Tropic.X.D.donePos _ _ _ _
                                                          (Tropic.X.D.scale _ _ _ _ _ _ _ _ q9 q11) q12 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 2) (Tropic.Step.of_zero _ _ true q13) :)
                                                        have q18 := fun (q16 : Tropic.Good q6 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 2) (Tropic.Step.of_zero _ _ true q16)
                                                        have q19 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) q18
                                                        let q20 : (Hy ℝ) := hnatCast c.L
                                                        have q21 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q20 q8) (@Iff.refl _) (@And.left _ _ (@Clock.L_trigger G c))
                                                        let q22 : (Hy ℝ) := hnatCast c.g
                                                        let q23 := Tropic.Op.pow q6 q22 1
                                                        let q24 := q22 ^ 3
                                                        let q25 : (Hy ℝ) := hnatCast (c.g ^ 3)
                                                        let q26 := q20 * q25
                                                        have q27 := Tropic.spot_intro q6 ({ base := 39, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q20) (Tropic.fork q6 2 (fun h =>
                                                                                              Tropic.Step.cost q6 q20) (Tropic.fork q6 3 (fun h => hnatCast (Clock.q c)) fun h => q22))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h =>
                                                          Tropic.Op.pow q6 q22 2) (Tropic.fork q6 6 (fun h => q23) fun h => q24)) (Tropic.fork q6 8 (fun h => q25) (Tropic.fork q6 9 (fun h => q26) fun h => q3))) }) 1 q20 39 rfl rfl
                                                        have q28 := Tropic.spot_intro q6 ({ base := 39, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q20) (Tropic.fork q6 2 (fun h =>
                                                                                              Tropic.Step.cost q6 q20) (Tropic.fork q6 3 (fun h => hnatCast (Clock.q c)) fun h => q22))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h =>
                                                          Tropic.Op.pow q6 q22 2) (Tropic.fork q6 6 (fun h => q23) fun h => q24)) (Tropic.fork q6 8 (fun h => q25) (Tropic.fork q6 9 (fun h => q26) fun h => q3))) }) 2
                                                          (Tropic.Step.cost q6 q20) 39 rfl rfl
                                                        let q29 := Tropic.Mag.join q6 q7 q20
                                                        have q30 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q29)
                                                        have q31 := Tropic.Mag.weak _ _ _ q7 _ _ q27 _ _ q28 (Tropic.Step.cost_lb q6 q20) (Tropic.Step.cmp_z _ _ _ _ q21) q30
                                                        have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 2 _ 39 rfl rfl) (@Tropic.Mag.rightMark q6 _ q7 _ (@Tropic.Mag.rootMark q6 _))) _ q31
                                                        have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q8 39 rfl rfl))) _ q32
                                                        have q34 := Tropic.spot_intro q6 ({ base := 39, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q20) (Tropic.fork q6 2 (fun h =>
                                                                                              Tropic.Step.cost q6 q20) (Tropic.fork q6 3 (fun h => hnatCast (Clock.q c)) fun h => q22))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h =>
                                                          Tropic.Op.pow q6 q22 2) (Tropic.fork q6 6 (fun h => q23) fun h => q24)) (Tropic.fork q6 8 (fun h => q25) (Tropic.fork q6 9 (fun h => q26) fun h => q3))) }) 0 q8 39 rfl rfl
                                                        have q35 := Tropic.checked q6 ({ base := 39, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q20) (Tropic.fork q6 2 (fun h =>
                                                                                           Tropic.Step.cost q6 q20) (Tropic.fork q6 3 (fun h => hnatCast (Clock.q c)) fun h => q22))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h =>
                                                          Tropic.Op.pow q6 q22 2) (Tropic.fork q6 6 (fun h => q23) fun h => q24)) (Tropic.fork q6 8 (fun h => q25) (Tropic.fork q6 9 (fun h => q26) fun h => q3))) }) (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.plus
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))))))) 39 rfl rfl
                                                        have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q27 q21 q19 _ q33 q35
                                                        have q37 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q22 q8) (@Iff.refl _) (@And.left _ _ (@Clock.g_trigger G c))
                                                        have q38 := Tropic.Step.prod_nz q6 q22 q22 (Tropic.Op.pow q6 q22 2) (Tropic.Op.powTwo q6 q22) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Step.cmp_z _ _ _ _ q37)
                                                        have q39 := Tropic.spot_intro q6 ({ base := 39, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q20) (Tropic.fork q6 2 (fun h =>
                                                                                              Tropic.Step.cost q6 q20) (Tropic.fork q6 3 (fun h => hnatCast (Clock.q c)) fun h => q22))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h =>
                                                          Tropic.Op.pow q6 q22 2) (Tropic.fork q6 6 (fun h => q23) fun h => q24)) (Tropic.fork q6 8 (fun h => q25) (Tropic.fork q6 9 (fun h => q26) fun h => q3))) }) 4 q22 39 rfl rfl
                                                        have q40 := Tropic.spot_intro q6 ({ base := 39, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q20) (Tropic.fork q6 2 (fun h =>
                                                                                              Tropic.Step.cost q6 q20) (Tropic.fork q6 3 (fun h => hnatCast (Clock.q c)) fun h => q22))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h =>
                                                          Tropic.Op.pow q6 q22 2) (Tropic.fork q6 6 (fun h => q23) fun h => q24)) (Tropic.fork q6 8 (fun h => q25) (Tropic.fork q6 9 (fun h => q26) fun h => q3))) }) 5
                                                          (Tropic.Op.pow q6 q22 2) 39 rfl rfl
                                                        have q41 := Tropic.Mag.ofMul _ _ _ _ q39 _ _ q39 _ _ q40 (Tropic.Op.powTwo q6 q22) q38
                                                        have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q29 _ (@Tropic.Mag.ofOne q6 _ _ q34)) _ (Tropic.Mag.ofUnit _ _ q29 _ q41)
                                                        have q44 := Tropic.Op.aliasEq _ _ _ (Tropic.Op.powOne q6 q22)
                                                        have q45 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
                                                        have q46 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                                                        have q47 := Tropic.X.NF.scale q6 q22 q23 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q22 (nat_lit 1) (@Cash.Proof.eps
                                                          (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                          (Tropic.X.NF.setup q6)))) 0 1 0 0 rfl q44 (Tropic.X.NF.atom q6 q22) q46
                                                        have q49 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩)
                                                          (⟨0, 1, 0⟩) rfl
                                                        have q50 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩)
                                                          (⟨1, 0, 0⟩) rfl
                                                        have q53 := fun (q43 : Tropic.Good q6 false false q23) => have q48 := (Tropic.X.D.good _ _ q22 _ _ _ q47 (Tropic.Step.of_zero _ _ true q43) :);
                                                          have q51 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q48 q49) (Tropic.X.NF.atom q6 q22) q50 :); have q52 := (Tropic.Step.sign_zero q6 q22
                                                          (Cash.NSARules.nat_nonneg c.g) q51 :); (Tropic.Step.cmp_z _ _ _ _ q37 q52 :)
                                                        have q54 := Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q6 q22 1 2) q53 q38
                                                        have q55 := Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q6 _ 6 q23 39 rfl rfl) _ _ q40 _ _ (@Tropic.spot_intro q6 _ 7 q24 39 rfl rfl) (Tropic.Op.powSplit q6 q22 1 2) q54
                                                        have q57 := Tropic.Op.aliasEq q6 q25 q24 (Cash.NSARules.nat_pow c.g 3)
                                                        have q58 := @Cash.Proof.preB _ (Tropic.X.NF.setup q6) q22 _ _ _ 1 2 q10
                                                        have q59 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
                                                        have q60 := @Cash.Proof.preB _ (Tropic.X.NF.setup q6) q22 _ _ _ 1 1 q10
                                                        have q61 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                                                        have q62 := Tropic.X.NF.mul _ q22 q22 (Tropic.Op.pow q6 q22 2) _ _ _ (Tropic.Op.powTwo q6 q22) (Tropic.X.NF.atom q6 q22) (Tropic.X.NF.atom q6 q22) q61
                                                        have q63 := Tropic.X.NF.mul _ _ _ _ _ _ _ (Tropic.Op.powSplit q6 q22 1 2) q47 q62 q59
                                                        let q64 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q22 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                        have q65 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q64
                                                        have q66 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
                                                        let q67 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q64
                                                        have q68 := Tropic.X.NF.scale q6 q24 q25 q67 q67 0 1 0 0 rfl q57 q63 q66
                                                        have q71 := fun (q56 : ¬Tropic.Cmp q6 q7 q24 q25) => have q69 := (Tropic.X.D.small q6 false q24 false q25 q67 q68 q56 :);
                                                          (Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q6 q22 1 2) q53 q38 (Tropic.X.D.donePos _ _ _ _ q69 q63) :)
                                                        have q72 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) q54
                                                        have q73 := Tropic.Step.prod_nz q6 q20 q25 q26 rfl (Tropic.Step.cmp_z _ _ _ _ q21) q72
                                                        have q74 := Tropic.Mag.ofMul _ _ _ _ q27 _ _ (@Tropic.spot_intro q6 _ 8 q25 39 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 9 q26 39 rfl rfl) rfl q73
                                                        have q75 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (hnatCast (Clock.q c)) q8) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                                                        have q76 := Tropic.spot_intro q6 ({ base := 39, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q20) (Tropic.fork q6 2 (fun h =>
                                                                                              Tropic.Step.cost q6 q20) (Tropic.fork q6 3 (fun h => hnatCast (Clock.q c)) fun h => q22))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h =>
                                                          Tropic.Op.pow q6 q22 2) (Tropic.fork q6 6 (fun h => q23) fun h => q24)) (Tropic.fork q6 8 (fun h => q25) (Tropic.fork q6 9 (fun h => q26) fun h => q3))) }) 3 (hnatCast
                                                          (Clock.q c)) 39 rfl rfl
                                                        have q77 := Tropic.spot_intro q6 ({ base := 39, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q20) (Tropic.fork q6 2 (fun h =>
                                                                                              Tropic.Step.cost q6 q20) (Tropic.fork q6 3 (fun h => hnatCast (Clock.q c)) fun h => q22))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h =>
                                                          Tropic.Op.pow q6 q22 2) (Tropic.fork q6 6 (fun h => q23) fun h => q24)) (Tropic.fork q6 8 (fun h => q25) (Tropic.fork q6 9 (fun h => q26) fun h => q3))) }) 10 q3 39 rfl rfl
                                                        have q87 := fun (q81 : ¬Tropic.Cmp q6 q7 q23 q22) => have q82 := (Tropic.X.D.small q6 false q23 false q22 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                                                          (Hy ℝ) (Tropic.X.NF.setup q6) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.X.NF.atom q6 q22) q81 :); have q83 := (Tropic.Step.of_zero _ _ true
                                                          (Tropic.X.D.donePos _ _ _ _ q82 q47) :); have q84 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q22 _ _ _ q47 q83) q49 :); have q85 := (Tropic.X.D.doneNeg _ _ _ _ _ q84
                                                          (Tropic.X.NF.atom q6 q22) q50 :); have q86 := (Tropic.Step.sign_zero q6 q22 (Cash.NSARules.nat_nonneg c.g) q85 :); (Tropic.Step.cmp_z _ _ _ _ q37 q86 :)
                                                        have q88 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 6 q23 39 rfl rfl) _ _ q39 (Classical.byContradiction q87) q53 q30
                                                        have q89 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 _ q29 _ q31 4) _ q88
                                                        have q90 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 _ q29 _ (@Tropic.Mag.marked q6 _ q29 q20 _ q28 (@Tropic.Mag.rightMark q6 q29 q7 q20 (Tropic.Mag.rootMark q6 q29))) 4) _ q89
                                                        have q94 := fun (q91 : ¬Tropic.Cmp q6 q7 q25 q24) => have q92 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q63 q91) q68 :);
                                                          (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) q54 q92 :)
                                                        have q95 := Tropic.spot_intro q6 ({ base := 39, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q20) (Tropic.fork q6 2 (fun h =>
                                                                                              Tropic.Step.cost q6 q20) (Tropic.fork q6 3 (fun h => hnatCast (Clock.q c)) fun h => q22))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h =>
                                                          Tropic.Op.pow q6 q22 2) (Tropic.fork q6 6 (fun h => q23) fun h => q24)) (Tropic.fork q6 8 (fun h => q25) (Tropic.fork q6 9 (fun h => q26) fun h => q3))) }) 8 q25 39 rfl rfl
                                                        have q96 := Tropic.spot_intro q6 ({ base := 39, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q20) (Tropic.fork q6 2 (fun h =>
                                                                                              Tropic.Step.cost q6 q20) (Tropic.fork q6 3 (fun h => hnatCast (Clock.q c)) fun h => q22))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h =>
                                                          Tropic.Op.pow q6 q22 2) (Tropic.fork q6 6 (fun h => q23) fun h => q24)) (Tropic.fork q6 8 (fun h => q25) (Tropic.fork q6 9 (fun h => q26) fun h => q3))) }) 7 q24 39 rfl rfl
                                                        have q97 := Tropic.Mag.weak _ _ _ _ _ _ q95 _ _ q96 (Classical.byContradiction q94) q72 q30
                                                        have q99 := Tropic.Step.prod_sign q6 q20 q25 q26 rfl false false (Cash.NSARules.nat_nonneg c.L) (trop_hnatCast (c.g ^ 3 :))
                                                        have q100 := Tropic.Op.aliasEq q6 q3 q26 (Cash.NSARules.nat_mul c.L (c.g ^ 3 :))
                                                        let q101 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q20 (nat_lit 1) q64)
                                                        have q102 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q20 _ _ _ 1 q65
                                                        have q103 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q102 rfl
                                                        have q104 := Tropic.X.NF.mul q6 q20 q25 q26 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q20 (nat_lit 1) (@Cash.Proof.eps
                                                          (Hy ℝ) (Tropic.X.NF.setup q6)))) q67 q101 (@Eq.refl (Hy ℝ) q26) (Tropic.X.NF.atom q6 q20) q68 q103
                                                        have q105 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q20 (nat_lit 1) q64)
                                                        have q106 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 (@Eq.refl Bool true)
                                                        have q107 := Tropic.X.NF.scale q6 q26 q3 q101 q101 0 1 0 0 (@Eq.refl Bool true) q100 q104 q106
                                                        have q111 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q20 (nat_lit 1) q64) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q112 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q20 (nat_lit 1) q64) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q115 := fun (q98 : ¬Tropic.Cmp q6 q7 q3 q26) => have q108 := (Tropic.X.D.small q6 false q3 false q26 q101 q104 q98 :); have q109 := (Tropic.Step.of_zero q6 q3 true
                                                          (Tropic.X.D.donePos _ _ _ _ q108 q107) :); have q110 := (Tropic.X.D.good q6 true q26 true q3 q101 q107 q109 :); have q113 := (Tropic.X.D.doneNeg _ _ _ _ _
                                                          (Tropic.X.D.negate _ _ _ _ _ q110 q111) q104 q112 :); (Tropic.Step.prod_nz q6 q20 q25 q26 rfl (Tropic.Step.cmp_z _ _ _ _ q21) q72 (Tropic.Step.sign_zero _ _ q99 q113) :)
                                                        have q119 := fun (q116 : Tropic.Good q6 false false q3) => have q117 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.negate q6 _ q26 q101 _ (@Tropic.X.D.good q6 _ q26 _ q3 q101 q107
                                                          (@Tropic.Step.of_zero q6 q3 _ q116)) q111) q104 q112 :); (Tropic.Step.prod_nz q6 q20 q25 q26 rfl (Tropic.Step.cmp_z _ _ _ _ q21) q72 (Tropic.Step.sign_zero _ _ q99 q117) :)
                                                        have q120 := Tropic.Mag.weak _ _ _ _ _ _ q77 _ _ (@Tropic.spot_intro q6 _ 9 q26 39 rfl rfl) (Classical.byContradiction q115) q119 q30
                                                        have q122 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩)
                                                          (⟨1, 0, 0⟩) rfl
                                                        have q123 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q22 (nat_lit 1)
                                                          (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                                                        have q124 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q122 q123
                                                        have q125 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q22 q20) (Tropic.X.NF.atom q6 q22) (Tropic.X.NF.atom q6 q20) q124
                                                        have q126 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q22 q20)) (Tropic.Op.leSub q6 q22 q20) (@And.right _ _ (@Clock.g_trigger G c))
                                                        have q127 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
                                                        have q128 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q49 q122 q127
                                                        have q129 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q22 _ _ _ q125 q126) q128
                                                        have q130 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩)
                                                          (⟨0, 1, 0⟩) rfl
                                                        have q132 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q22 (nat_lit 1)
                                                          (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
                                                        have q133 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q122 q132
                                                        have q137 := fun (q121 : ¬Tropic.Cmp q6 q7 q22 q20) => have q131 := (Tropic.X.D.small q6 true q22 true q20 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                                                          (Hy ℝ) (Tropic.X.NF.setup q6) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.X.NF.atom q6 q20) q121 :); have q134 := (Tropic.X.D.plus _ _ _ _ _ _
                                                          (Tropic.X.D.negate _ _ _ _ _ q131 q130) q129 q133 :); have q135 := (Tropic.X.D.doneNeg _ _ _ _ _ q134 (Tropic.X.NF.atom q6 q22) q50 :); have q136 := (Tropic.Step.sign_zero q6 q22
                                                          (Cash.NSARules.nat_nonneg c.g) q135 :); (Tropic.Step.cmp_z _ _ _ _ q37 q136 :)
                                                        have q138 := Tropic.Mag.weak _ _ _ _ _ _ q39 _ _ q27 (Classical.byContradiction q137) (Tropic.Step.cmp_z _ _ _ _ q37) q30
                                                        have q139 := Tropic.Mag.plus _ _ _ _ q120 _ (Tropic.Mag.times _ _ _ _ q138 3)
                                                        have q140 := Tropic.Mag.plus _ _ _ _ q90 _ (Tropic.Mag.plus _ _ _ _ q97 _ q139)
                                                        have q144 := fun (q1 : ¬Grow 2 q3 (hnatCast (Clock.q c))) => have q78 := (Tropic.Mag.strong _ _ q29 q7 _ _ q76 _ _ q77 q1 (Tropic.Step.cmp_z _ _ _ _ q75) :);
                                                          have q79 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q74) _ q78 :); have q80 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q55) _ q79 :);
                                                          have q141 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q42 _ q80) _ q140 :); have q142 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ (@Tropic.spot_intro q6 _ 3 _ 39 rfl rfl)
                                                          (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.L_trigger G c))) q19 _ q141 (@Tropic.checked q6 _ _ 39 rfl (@Eq.refl Bool true)) :);
                                                          (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q142) :)
                                                        exact Classical.byContradiction q144)⟩

end OAI.NumberTheory.EllipticRank.SAM
