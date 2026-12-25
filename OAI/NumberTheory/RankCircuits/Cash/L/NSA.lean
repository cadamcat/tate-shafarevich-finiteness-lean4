-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Cash.L
public import OAI.NumberTheory.RankCircuits.Cash.NSA
public import OAI.NumberTheory.RankCircuits.NSA.Analytic

/-! Hyperreal extension for lcash. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Cash.L.HRules

open OAI.NumberTheory.RankCircuits.NSA

instance hyperLaw : Law ℝˢ where
  log := hlog
  zero := by (suffices q0 : @Eq ℝ (@Real.log (@OfNat.ofNat ℝ (nat_lit 0) (@Zero.toOfNat0 ℝ Real.instField.toDivisionRing.toAddZeroClass.toZero))) (@OfNat.ofNat ℝ (nat_lit 0)
                (@Zero.toOfNat0 ℝ Real.instField.toDivisionRing.toAddZeroClass.toZero)) from (by
                 set_option backward.isDefEq.respectTransparency false in
                 have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                 have q2 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q1 (@Transfer.tr_std ShelfModel.Stage.first ℝ 0)
                 have q3 := Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 0) _ q2
                 have q4 := Transfer.tr_eq _ _ (hlog 0) _ _ _ q3 (@Transfer.tr_std ShelfModel.Stage.first ℝ 0)
                 exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); exact Real.log_zero
  one := by (suffices q0 : @Eq ℝ (@Real.log (@OfNat.ofNat ℝ (nat_lit 1) (@One.toOfNat1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toOne))) (@OfNat.ofNat ℝ (nat_lit 0)
               (@Zero.toOfNat0 ℝ Real.instField.toDivisionRing.toAddZeroClass.toZero)) from (by
                set_option backward.isDefEq.respectTransparency false in
                have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                have q2 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q1 (@Transfer.tr_std ShelfModel.Stage.first ℝ 1)
                have q3 := Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 1) _ q2
                have q4 := Transfer.tr_eq _ _ (hlog 1) _ _ _ q3 (@Transfer.tr_std ShelfModel.Stage.first ℝ 0)
                exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); exact Real.log_one
  neg := by (suffices q0 : ∀ (x : ℝ), @Eq ℝ (@Real.log (@Neg.neg ℝ (@NegZeroClass.toNeg ℝ (@SubNegZeroMonoid.toNegZeroClass ℝ (@SubtractionMonoid.toSubNegZeroMonoid ℝ
               (@AddGroup.toSubtractionMonoid ℝ Real.instField.toDivisionRing.toAddGroupWithOne.toAddGroup)))) x)) (Real.log x) from (by
                set_option backward.isDefEq.respectTransparency false in
                have q11 := fun (q1 : Obj.El (fixed ℝ)) (q2 : Reidx ShelfModel.Stage.first) (q3 : ShelfModel.Sample → ℝ) (q4 : Rep q2.stage q1 q3) =>
                  have q5 := (@instNegHy._proof_1 ℝ SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toNeg q1 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q1 _ q3 (@Transfer.Prog.models_empty q2.stage) q4 :);
                  have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (-q1) _ (fun i => -q3 i) (@Transfer.Prog.models_empty q2.stage) (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q6) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
                  (hlog._proof_1 (-q1)) _ q7 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q1) _ q6 :); (Transfer.tr_eq _ _ (hlog (-q1)) (hlog q1) _ _ q8 q9 :)
                have q12 := @Transfer.tr_all ShelfModel.Stage.first (fixed ℝ) (fun i => ℝ) (fun x => hlog (-x) = hlog x) (fun i x => Real.log (-x) = Real.log x) (@Transfer.tr_std ShelfModel.Stage.first Type ℝ) q11
                exact Transfer.finish _ _ q12 (fun (q13 : ShelfModel.Sample) => q0))); exact Real.log_neg_eq_log
  strict := by (suffices q0 : ∀ (x : ℝ), ∀ (y : ℝ), (@LT.lt ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLT (@OfNat.ofNat ℝ (nat_lit 0)
                  (@Zero.toOfNat0 ℝ Real.instField.toDivisionRing.toAddZeroClass.toZero)) x) → (@LT.lt ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLT x y) → @LT.lt ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLT
                  (Real.log x) (Real.log y) from (by
                   set_option backward.isDefEq.respectTransparency false in
                   have q24 := fun (q1 : Obj.El (fixed ℝ)) (q2 : Reidx ShelfModel.Stage.first) (q3 : ShelfModel.Sample → ℝ) (q4 : Rep q2.stage q1 q3) => have q22 := (fun (q5 : Obj.El (fixed ℝ)) (q6 : Reidx q2.stage)
                     (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q6.stage q5 q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q6.stage) (@Transfer.tr_std q6.stage ℝ 0) :);
                     have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q1 _ (fun i => q3 (q6.run i)) q9 (Rep.reidx q4 q6) :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q10 :);
                     have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q1 _ (fun i => q3 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q4 q6) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
                     (hlog._proof_1 q1) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog q1) _ (fun i => Real.log (q3 (q6.run i))) (@Transfer.Prog.models_empty q6.stage) q13 :);
                     have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q5 _ q7 (@Transfer.Prog.models_empty q6.stage) q8 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q5) _ q15 :);
                     have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog q5) _ (fun i => Real.log (q7 i)) q14 q16 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q17 :);
                     have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q5 _ q7 q12 q8 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q19 :); (Transfer.tr_arrow _ _ _ _ q11
                     (Transfer.tr_arrow _ _ _ _ q20 q18) :) :); (Transfer.tr_all _ _ (fun y => 0 < q1 → q1 < y → hlog q1 < hlog y) (fun i y => 0 < q3 i → q3 i < y → Real.log (q3 i) < Real.log y) (@Transfer.tr_std q2.stage Type ℝ) q22 :)
                   have q25 := Transfer.tr_all _ _ (fun x => ∀ (y : Obj.El (fixed ℝ)), 0 < x → x < y → hlog x < hlog y) (fun i x => ∀ (y : ℝ), 0 < x → x < y → Real.log x < Real.log y) (@Transfer.tr_std ShelfModel.Stage.first Type ℝ) q24
                   exact Transfer.finish _ _ q25 (fun (q26 : ShelfModel.Sample) => q0))); exact Law.strict (K := ℝ)
  prod := by (suffices q0 : ∀ (x : ℝ), ∀ (y : ℝ), (@Not (@Eq ℝ x (@OfNat.ofNat ℝ (nat_lit 0) (@Zero.toOfNat0 ℝ Real.instField.toDivisionRing.toAddZeroClass.toZero)))) → (@Not (@Eq ℝ y (@OfNat.ofNat ℝ (nat_lit 0)
                (@Zero.toOfNat0 ℝ Real.instField.toDivisionRing.toAddZeroClass.toZero)))) → @Eq ℝ (@Real.log (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toMul) x y)) (@HAdd.hAdd ℝ ℝ ℝ
                (@instHAdd ℝ Real.instField.toDivisionRing.toAdd) (Real.log x) (Real.log y)) from (by
                 set_option backward.isDefEq.respectTransparency false in
                 let q2 := fixed ℝ
                 have q28 := fun (q1 : Obj.El q2) (q3 : Reidx ShelfModel.Stage.first) (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q3.stage q1 q4) => have q26 := (fun (q6 : Obj.El q2) (q7 : Reidx q3.stage) (q8 : ShelfModel.Sample → ℝ)
                   (q9 : Rep q7.stage q6 q8) => have q10 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q5 q7) (@Transfer.tr_std q7.stage ℝ 0) :); have q11 := (Transfer.tr_eq _ _ _ _ _ _ q9 (@Transfer.tr_std q7.stage ℝ 0) :);
                   have q12 := (@instMulHy._proof_1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toMul q1 q6 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ q1 _ (fun i => q4 (q7.run i))
                   (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ q6 _ q8 q13 q9 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ (q1 * q6) _ (fun i =>
                   q4 (q7.run i) * q8 i) (@Transfer.Prog.models_empty q7.stage) (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q14) :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (q1 * q6)) _ q15 :);
                   have q17 := (@instAddHy._proof_1 ℝ Real.instField.toDivisionRing.toAdd (hlog q1) (hlog q6) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q1) _ q13 :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                   ℝ) q2 _ (hlog q1) _ (fun i => Real.log (q4 (q7.run i))) (@Transfer.Prog.models_empty q7.stage) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ q6 _ q8 (@Transfer.Prog.models_empty q7.stage) q9 :);
                   have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q6) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q2 _ (hlog q6) _ (fun i => Real.log (q8 i)) q19 q21 :); have q23 := (Transfer.tr_eq _ _
                   (hlog (q1 * q6)) _ _ _ q16 (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q22) :); have q24 := (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not _ _ q11) q23 :); (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not _ _ q10) q24 :) :);
                   (Transfer.tr_all _ _ (fun y => q1 ≠ 0 → y ≠ 0 → hlog (q1 * y) = hlog q1 + hlog y) (fun i y => ¬q4 i = 0 → ¬y = 0 → Real.log (q4 i * y) = Real.log (q4 i) + Real.log y) (@Transfer.tr_std q3.stage Type ℝ) q26 :)
                 have q29 := Transfer.tr_all _ _ (fun x => ∀ (y : Obj.El q2), x ≠ 0 → y ≠ 0 → hlog (x * y) = hlog x + hlog y) (fun i x => ∀ (y : ℝ), ¬x = 0 → ¬y = 0 → Real.log (x * y) = Real.log x + Real.log y)
                   (@Transfer.tr_std ShelfModel.Stage.first Type ℝ) q28
                 exact Transfer.finish _ _ q29 (fun (q30 : ShelfModel.Sample) => q0))); exact Law.prod (K := ℝ)
  tangent := by (suffices q0 : ∀ (x : ℝ), (@LT.lt ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLT (@OfNat.ofNat ℝ (nat_lit 0) (@Zero.toOfNat0 ℝ Real.instField.toDivisionRing.toAddZeroClass.toZero)) x) → (@Not (@Eq ℝ x
                   (@OfNat.ofNat ℝ (nat_lit 1) (@One.toOfNat1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toOne)))) → @LT.lt ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLT (Real.log x) (@HSub.hSub ℝ ℝ ℝ
                   (@instHSub ℝ Real.instField.toDivisionRing.toAddGroupWithOne.toAddGroup.toSub) x (@OfNat.ofNat ℝ (nat_lit 1) (@One.toOfNat1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toOne))) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    have q17 := fun (q1 : Obj.El (fixed ℝ)) (q2 : Reidx ShelfModel.Stage.first) (q3 : ShelfModel.Sample → ℝ) (q4 : Rep q2.stage q1 q3) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0)
                      (@Transfer.Prog.models_empty q2.stage) (@Transfer.tr_std q2.stage ℝ 0) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q1 _ q3 q5 q4 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                      ρ.1.2 < ρ.2) _ _ q6 :); have q8 := (Transfer.tr_eq _ _ _ _ _ _ q4 (@Transfer.tr_std q2.stage ℝ 1) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q1 _ q3
                      (@Transfer.Prog.models_empty q2.stage) q4 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q1) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog q1) _ (fun i => Real.log
                      (q3 i)) (@Transfer.Prog.models_empty q2.stage) q10 :); have q12 := (@instSubHy._proof_1 ℝ Real.instField.toDivisionRing.toAddGroupWithOne.toAddGroup.toSub q1 1 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                      (fixed ℝ) _ 1 _ (fun i => 1) q9 (@Transfer.tr_std q2.stage ℝ 1) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (q1 - 1) _ (fun i => q3 i - 1) q11 (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q13) :);
                      have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q14 :); have q16 := (Transfer.tr_arrow _ _ _ _ (Transfer.tr_not _ _ q8) q15 :); (Transfer.tr_arrow _ _ _ _ q7 q16 :)
                    have q18 := Transfer.tr_all _ _ (fun x => 0 < x → x ≠ 1 → hlog x < x - 1) (fun i x => 0 < x → ¬x = 1 → Real.log x < x - 1) (@Transfer.tr_std ShelfModel.Stage.first Type ℝ) q17
                    exact Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => q0))); exact Law.tangent (K := ℝ)
  two := by (suffices q0 : @And (@LT.lt ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLT (@HDiv.hDiv ℝ ℝ ℝ (@instHDiv ℝ Real.instField.toDivisionRing.toDivInvMonoid.toDiv)
               (@Nat.cast ℝ Real.instField.toDivisionRing.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast (nat_lit 69314718)) (@Nat.cast ℝ Real.instField.toDivisionRing.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast
               (nat_lit 100000000))) (@Real.log (@Nat.cast ℝ Real.instField.toDivisionRing.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast (nat_lit 2)))) (@LT.lt ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLT (@Real.log
               (@Nat.cast ℝ Real.instField.toDivisionRing.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast (nat_lit 2))) (@HDiv.hDiv ℝ ℝ ℝ (@instHDiv ℝ Real.instField.toDivisionRing.toDivInvMonoid.toDiv)
               (@Nat.cast ℝ Real.instField.toDivisionRing.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast (nat_lit 69314719)) (@Nat.cast ℝ Real.instField.toDivisionRing.toNonAssocSemiring.toAddCommMonoidWithOne.toNatCast
               (nat_lit 100000000)))) from (by
                set_option backward.isDefEq.respectTransparency false in
                have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 69314716)
                have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99999998)
                have q4 := @instDivHy._proof_1 ℝ Real.instField.toDivisionRing.toDivInvMonoid.toDiv 69314718 100000000
                have q5 := Transfer.Prog.rep_read _ _ _ _ _ q4 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q1 (@Transfer.tr_std _ ℝ _)) (@Transfer.tr_std _ ℝ _))
                have q6 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (69314718 / 100000000) _ (fun i => Nat.cast 69314718 / Nat.cast 100000000) q1 q5
                have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                have q8 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast 2)
                have q9 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) q1 q8
                have q10 := Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q9
                have q11 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q6 q10
                have q12 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q11
                have q13 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q1 q10
                have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 69314717)
                have q15 := @instDivHy._proof_1 ℝ Real.instField.toDivisionRing.toDivInvMonoid.toDiv 69314719 100000000
                have q16 := Transfer.Prog.rep_read _ _ _ _ _ q15 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q1 (@Transfer.tr_std _ ℝ _)) (@Transfer.tr_std _ ℝ _))
                have q17 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (69314719 / 100000000) _ (fun i => Nat.cast 69314719 / Nat.cast 100000000) q13 q16
                have q18 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q17
                exact Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q12 q18) (fun (q19 : ShelfModel.Sample) => q0))); exact Law.two (K := ℝ)

theorem stdLog (x : ℝ) : std (Real.log x) = hlog (std x) :=
  by (suffices q0 : Real.log x = Real.log x from (by
         set_option backward.isDefEq.respectTransparency false in
         have q1 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Real.log x)
         have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
         have q3 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std x) _ (fun i => x) q2 (@Transfer.tr_std ShelfModel.Stage.first ℝ x)
         have q4 := Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (std x)) _ q3
         exact Transfer.finish _ _ (Transfer.tr_eq _ _ _ (hlog (std x)) _ _ q1 q4) (fun (q5 : ShelfModel.Sample) => q0))); rfl

theorem stdExp (x : ℝ) : std (Real.exp x) = hexp (std x) :=
  by (suffices q0 : Real.exp x = Real.exp x from (by
         set_option backward.isDefEq.respectTransparency false in
         have q1 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Real.exp x)
         have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
         have q3 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std x) _ (fun i => x) q2 (@Transfer.tr_std ShelfModel.Stage.first ℝ x)
         have q4 := Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 (std x)) _ q3
         exact Transfer.finish _ _ (Transfer.tr_eq _ _ _ (hexp (std x)) _ _ q1 q4) (fun (q5 : ShelfModel.Sample) => q0))); rfl

theorem stdLogb (x y : ℝ) :
    std (Real.logb x y) = hlog (std y) / hlog (std x) :=
  by (suffices q0 : Real.logb x y = Real.log y / Real.log x from (by
         set_option backward.isDefEq.respectTransparency false in
         have q1 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Real.logb x y)
         have q2 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hlog (std y)) (hlog (std x))
         have q3 := @Transfer.Prog.models_empty ShelfModel.Stage.first
         have q4 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std y) _ (fun i => y) q3 (@Transfer.tr_std ShelfModel.Stage.first ℝ y)
         have q5 := Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (std y)) _ q4
         have q6 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog (std y)) _ (fun i => Real.log y) q3 q5
         have q7 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std x) _ (fun i => x) q3 (@Transfer.tr_std ShelfModel.Stage.first ℝ x)
         have q8 := Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (std x)) _ q7
         have q9 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog (std x)) _ (fun i => Real.log x) q6 q8
         have q10 := Transfer.tr_eq _ _ _ _ _ _ q1 (Transfer.Prog.rep_read _ _ _ _ _ q2 _ q9)
         exact Transfer.finish _ _ q10 (fun (q11 : ShelfModel.Sample) => q0))); rfl

theorem stdRpow (x y : ℝ) :
    std (x ^ y) = std x ^ std y :=
  by (suffices q0 : x ^ y = x ^ y from (by
         set_option backward.isDefEq.respectTransparency false in
         have q1 := @Transfer.tr_std ShelfModel.Stage.first ℝ (x ^ y :)
         have q2 := @instPowHy._proof_1 ℝ ℝ Real.instPow (std x) (std y)
         have q3 := @Transfer.Prog.models_empty ShelfModel.Stage.first
         have q4 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std x) _ (fun i => x) q3 (@Transfer.tr_std ShelfModel.Stage.first ℝ x)
         have q5 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std y) _ (fun i => y) q4 (@Transfer.tr_std ShelfModel.Stage.first ℝ y)
         have q6 := Transfer.tr_eq _ _ _ _ _ _ q1 (Transfer.Prog.rep_read _ _ _ _ _ q2 _ q5)
         exact Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => q0))); rfl

theorem stdRpowFn (x y : ℝ) :
    std (Real.rpow x y) = std x ^ std y :=
  stdRpow x y

theorem exp (x : ℝˢ) :
    0 < hexp x ∧ hlog (hexp x) = x :=
  by (suffices q0 : ∀ (x : ℝ), 0 < Real.exp x ∧ Real.log (Real.exp x) = x from (by
         set_option backward.isDefEq.respectTransparency false in
         have q16 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q14 := (fun
           (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
           (hexp._proof_1 x) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp x) _ (fun i => Real.exp (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
           have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hexp x) _ (fun i => Real.exp (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hexp x)) _ q9 :);
           have q11 := (Transfer.tr_and _ _ _ _ q8 (Transfer.tr_eq _ _ (hlog (hexp x)) _ _ _ q10 q3) :); have q13 := (Transfer.finish _ _ q11 (fun (q12 : ShelfModel.Sample) => q0 (q2 q12)) :); (Transfer.doneBase q1 _ q13 :) :);
           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q14 :)
         exact Transfer.doneClose _ _ q16); clear x; intro x); exact Rules.exp x

theorem inv (x : ℝˢ) :
    (x⁻¹ = 0 ∨ x ≠ 0) ∧ (x = 0 ∨ x⁻¹ ≠ 0) ∧ hlog x⁻¹ = -hlog x :=
  by (suffices q0 : ∀ (x : ℝ), (x⁻¹ = 0 ∨ ¬x = 0) ∧ (x = 0 ∨ ¬x⁻¹ = 0) ∧ Real.log x⁻¹ = -Real.log x from (by
         set_option backward.isDefEq.respectTransparency false in
         have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
           have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv x) _ q4 :); have q6 := (Transfer.tr_eq _ _ _ _ _ _ q5 (@Transfer.tr_std q1 ℝ 0) :); have q7 := (Transfer.tr_eq _ _ _ _ _ _ q3
           (@Transfer.tr_std q1 ℝ 0) :); have q8 := (Transfer.tr_or _ _ _ _ q6 (Transfer.tr_not _ _ q7) :); have q9 := (Transfer.tr_or _ _ _ _ q7 (Transfer.tr_not _ _ q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
           (x⁻¹) _ (fun i => (q2 i)⁻¹) (@Transfer.Prog.models_empty q1) q5 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (x⁻¹)) _ q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 x) _ q4 :);
           have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog x) _ (fun i => Real.log (q2 i)) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg
           (hlog x)) _ q13 :); have q15 := (Transfer.tr_and _ _ _ _ q9 (Transfer.tr_eq _ _ (hlog x⁻¹) _ _ _ q11 q14) :); have q17 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q8 q15) (fun (q16 : ShelfModel.Sample) => q0 (q2 q16)) :);
           (Transfer.doneBase q1 _ q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q18 :)
         exact Transfer.doneClose _ _ q20); clear x; intro x); exact Rules.inv x

theorem abs (x : ℝˢ) :
    (|x| = 0 ∨ x ≠ 0) ∧ (x = 0 ∨ 0 < |x|) ∧ hlog |x| = hlog x :=
  by (suffices q0 : ∀ (x2 : ℝ), @And (@Or (@Eq ℝ (@_root_.abs ℝ instDistribLatticeOfLinearOrder.toLattice _ x2) 0) (¬x2 = 0)) (@And (@Or (x2 = 0) (@LT.lt ℝ _ 0 (@_root_.abs ℝ instDistribLatticeOfLinearOrder.toLattice _ x2))) (@Eq ℝ
        (@Real.log (@_root_.abs ℝ instDistribLatticeOfLinearOrder.toLattice _ x2)) (Real.log x2))) from (by
         set_option backward.isDefEq.respectTransparency false in
         have q4 := @internal_abs ℝ Real.linearOrder Real.instAddGroup x
         have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q5 x q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q6 (@Transfer.Prog.models_empty q5) q7 :);
           have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ (fixed ℝ) _ q8 (@Transfer.tr_std q5 Type ℝ) :); (Transfer.doneBase q5 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type ℝ) q10 :)
         have q30 := fun (q1 : ShelfModel.Stage) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q28 := (fun
           (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
           (Transfer.doneClose _ _ q12) _ q13 :); have q15 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.rep_rewrite _ _ _ q4 _ _ q14) (@Transfer.tr_std q1 ℝ 0) :); have q16 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 ℝ 0) :);
           have q17 := (Transfer.tr_or _ _ _ _ q15 (Transfer.tr_not _ _ q16) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (|x|) _ (fun i => |q2 i|) q18 (Transfer.rep_rewrite _ _ _ q4 _ _ q14) :);
           have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (|x|) _ (fun i => |q2 i|) (@Transfer.Prog.models_empty q1)
           (Transfer.rep_rewrite _ _ _ q4 _ _ q14) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (|x|)) _ q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 x) _ q13 :); have q24 := (Transfer.tr_eq _ _
           (hlog |x|) (hlog x) _ _ q22 q23 :); have q25 := (Transfer.tr_and _ _ _ _ (Transfer.tr_or _ _ _ _ q16 q20) q24 :); have q27 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q17 q25) (fun (q26 : ShelfModel.Sample) => q0
           (q2 q26)) :); (Transfer.doneBase q1 _ q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q28 :)
         exact Transfer.doneClose _ _ q30); clear x; intro x); exact Rules.abs x

theorem sqrt (x : ℝˢ) :
    (hsqrt x) = (hsqrt x) ∧ (hlog (hsqrt x) = hlog x / 2 ∨ x < 0) :=
  by (suffices q0 : ∀ (x : ℝ), √x = √x ∧ (Real.log √x = Real.log x / Nat.cast (nat_lit 2) ∨ x < OfNat.ofNat (nat_lit 0)) from (by
         set_option backward.isDefEq.respectTransparency false in
         have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         have q9 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hlog x) 2
         have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
           have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (hsqrt._proof_1 x) _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hsqrt x) _ (fun i => √(q2 i)) (@Transfer.Prog.models_empty q1) q5 :);
           have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hsqrt x)) _ q6 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 x) _ q4 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog x) _
           (fun i => Real.log (q2 i)) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) q11 (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :);
           have q13 := (Transfer.tr_eq _ _ (hlog (hsqrt x)) _ _ _ q7 (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q12) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q4 (@Transfer.tr_std q1 ℝ 0) :);
           have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q14 :); have q16 := (Transfer.tr_and _ _ _ _ (Transfer.tr_eq _ _ (hsqrt x) (hsqrt x) _ _ q5 q5) (Transfer.tr_or _ _ _ _ q13 q15) :);
           have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 (q2 q17)) :); (Transfer.doneBase q1 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q19 :)
         exact Transfer.doneClose _ _ q21); clear x; intro x); exact Rules.sqrt x

theorem rpow (x y : ℝˢ) :
    (x ^ y = 1 ∨ y ≠ 0) ∧
    (x ^ y = 0 ∨ x ≠ 0 ∨ y = 0) ∧
    (x < 0 ∨ 0 ≤ x ^ y) ∧
    (x ≤ 0 ∨ 0 < x ^ y) ∧
    (x < 0 ∨ hlog (x ^ y) = y * hlog x) :=
  by (suffices q0 : ∀ (x y : ℝ), (x ^ y = 1 ∨ ¬y = 0) ∧ (x ^ y = 0 ∨ ¬x = 0 ∨ y = 0) ∧ (x < 0 ∨ 0 ≤ x ^ y) ∧ (x ≤ 0 ∨ 0 < x ^ y) ∧ (x < 0 ∨ Real.log (x ^ y) = y * Real.log x) from (by
         set_option backward.isDefEq.respectTransparency false in
         have q39 := fun (q1 : ShelfModel.Stage) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q37 := (fun
           (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.tr_eq _ _ _ _ _ _ q3
           (@Transfer.tr_std q1 ℝ 0) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q6 (@Transfer.tr_std q1 ℝ 0) :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q15 :);
           have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 x) _ q6 :); have q35 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 y q4) =>
           have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℝ ℝ Real.instPow x y) _ q7 :); have q9 := (Transfer.tr_eq _ _ _ _ _ _ q8
           (@Transfer.tr_std q1 ℝ 1) :); have q10 := (Transfer.tr_eq _ _ _ _ _ _ q5 (@Transfer.tr_std q1 ℝ 0) :); have q11 := (Transfer.tr_or _ _ _ _ q9 (Transfer.tr_not _ _ q10) :); have q12 := (Transfer.tr_eq _ _ _ _ _ _ q8
           (@Transfer.tr_std q1 ℝ 0) :); have q14 := (Transfer.tr_or _ _ _ _ (Transfer.tr_not _ _ q13) q10 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x ^ y :) _ (fun i => q2 i ^ q4 i :) q17 q8 :);
           have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q18 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q18 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x ^ y :) _
           (fun i => q2 i ^ q4 i :) (@Transfer.Prog.models_empty q1) q8 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (x ^ y :)) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q4
           (@Transfer.Prog.models_empty q1) q5 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog x) _ (fun i => Real.log (q2 i)) q24 q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
           (@instMulHy._proof_1 ℝ Real.instMul y (hlog x)) _ q26 :); have q28 := (Transfer.tr_eq _ _ (hlog (x ^ y) :) _ _ _ q23 q27 :); have q29 := (Transfer.tr_and _ _ _ _ (Transfer.tr_or _ _ _ _ q20 q21)
           (Transfer.tr_or _ _ _ _ q16 q28) :); have q30 := (Transfer.tr_and _ _ _ _ (Transfer.tr_or _ _ _ _ q16 q19) q29 :); have q31 := (Transfer.tr_and _ _ _ _ (Transfer.tr_or _ _ _ _ q12 q14) q30 :); have q33 := (fun
           (q32 : ShelfModel.Sample) => q0 (q2 q32) (q4 q32) :); have q34 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q11 q31) q33 :); (Transfer.doneBase q1 _ q34 :) :); (Transfer.dischargeFixed _ _ _ _ _
           (@Transfer.tr_std q1 Type ℝ) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q37 :)
         exact Transfer.doneClose _ _ q39); clear x y; intro x y); exact Rules.rpow x y

theorem npow (x : ℝˢ) (n : ℕ) :
    (x ^ n = 1 ∨ (n : ℝˢ) ≠ 0) ∧
    (x ^ n = 0 ∨ x ≠ 0 ∨ (n : ℝˢ) = 0) ∧
    (x = 0 ∨ x ^ n ≠ 0) ∧
    hlog (x ^ n) = n * hlog x :=
  by (suffices q0 : ∀ (x3 : ℝ), @And (@Or (x3 ^ n = 1) (@Not (@Eq ℝ (Nat.cast n) 0))) (@And (@Or (x3 ^ n = 0) (@Or (¬x3 = 0) (@Eq ℝ (Nat.cast n) 0))) ((x3 = 0 ∨ ¬x3 ^ n = 0) ∧ Real.log (x3 ^ n) = Nat.cast n * Real.log x3)) from (by
         set_option backward.isDefEq.respectTransparency false in
         have q4 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow n x
         have q15 := @instMulHy._proof_1 ℝ Real.instMul (Nat.cast n) (hlog x)
         have q25 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.tr_eq _ _ _ _ _ _ (@Transfer.tr_std q1 ℝ (Nat.cast n)) (@Transfer.tr_std q1 ℝ 0) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Nat.cast n) _
           (fun i => Nat.cast n) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast n)) :); have q23 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
           (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q5) (@Transfer.tr_std q1 ℝ 1) :); have q8 := (Transfer.tr_or _ _ _ _ q6
           (Transfer.tr_not _ _ q7) :); have q9 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q5) (@Transfer.tr_std q1 ℝ 0) :); have q10 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 ℝ 0) :);
           have q11 := (Transfer.tr_or _ _ _ _ (Transfer.tr_not _ _ q10) q7 :); have q12 := (Transfer.tr_or _ _ _ _ q10 (Transfer.tr_not _ _ q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x ^ n :) _ (fun i =>
           q2 i ^ n :) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q5) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (x ^ n :)) _ q13 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
           (hlog._proof_1 x) _ q5 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog x) _ (fun i => Real.log (q2 i)) q16 q17 :); have q19 := (Transfer.tr_eq _ _ (hlog (x ^ n) :) _ _ _ q14
           (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q18) :); have q20 := (Transfer.tr_and _ _ _ _ (Transfer.tr_or _ _ _ _ q9 q11) (Transfer.tr_and _ _ _ _ q12 q19) :); have q22 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q8 q20) (fun
           (q21 : ShelfModel.Sample) => q0 (q2 q21)) :); (Transfer.doneBase q1 _ q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q23 :)
         exact Transfer.doneClose _ _ q25); clear x; intro x); exact Rules.npow x n

theorem hnpow (x : ℝˢ) (n : ℕˢ) :
    (x ^ n = 1 ∨ (n : ℝˢ) ≠ 0) ∧
    (x ^ n = 0 ∨ x ≠ 0 ∨ (n : ℝˢ) = 0) ∧
    (x = 0 ∨ x ^ n ≠ 0) ∧
    hlog (x ^ n) = n * hlog x :=
  by (suffices q0 : ∀ (x3 : ℝ), ∀ (x4 : ℕ), @And (@Or (x3 ^ x4 = 1) (@Not (@Eq ℝ (Nat.cast x4) 0))) (@And (@Or (x3 ^ x4 = 0) (@Or (¬x3 = 0) (@Eq ℝ (Nat.cast x4) 0))) ((x3 = 0 ∨ ¬x3 ^ x4 = 0) ∧ Real.log
        (x3 ^ x4) = Nat.cast x4 * Real.log x3)) from (by
         set_option backward.isDefEq.respectTransparency false in
         have q20 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast n) (hlog x)
         have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
           have q15 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 ℝ 0) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 x) _ q6 :); have q29 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) =>
           have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℝ ℕ NPow.toPow x n) _ q7 :); have q9 := (Transfer.tr_eq _ _ _ _ _ _ q8
           (@Transfer.tr_std q1 ℝ 1) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
           (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q10 :); have q12 := (Transfer.tr_eq _ _ (hnatCast n) _ _ _ q11 (@Transfer.tr_std q1 ℝ 0) :); have q13 := (Transfer.tr_or _ _ _ _ q9 (Transfer.tr_not _ _ q12) :);
           have q14 := (Transfer.tr_eq _ _ _ _ _ _ q8 (@Transfer.tr_std q1 ℝ 0) :); have q16 := (Transfer.tr_or _ _ _ _ (Transfer.tr_not _ _ q15) q12 :); have q17 := (Transfer.tr_or _ _ _ _ q15 (Transfer.tr_not _ _ q14) :);
           have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x ^ n :) _ (fun i => q2 i ^ q4 i :) (@Transfer.Prog.models_empty q1) q8 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (x ^ n :)) _ q18 :);
           have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q4 i)) (@Transfer.Prog.models_empty q1) q11 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog x) _
           (fun i => Real.log (q2 i)) q21 q22 :); have q24 := (Transfer.tr_eq _ _ (hlog (x ^ n) :) _ _ _ q19 (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q23) :); have q25 := (Transfer.tr_and _ _ _ _ (Transfer.tr_or _ _ _ _ q14 q16)
           (Transfer.tr_and _ _ _ _ q17 q24) :); have q27 := (fun (q26 : ShelfModel.Sample) => q0 (q2 q26) (q4 q26) :); have q28 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q13 q25) q27 :); (Transfer.doneBase q1 _ q28 :) :);
           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q31 :)
         exact Transfer.doneClose _ _ q33); clear x n; intro x n); exact Rules.npow x n

theorem zpow (x : ℝˢ) (n : ℤ) :
    (x ^ n = 1 ∨ (n : ℝˢ) ≠ 0) ∧
    (x ^ n = 0 ∨ x ≠ 0 ∨ (n : ℝˢ) = 0) ∧
    (x < 0 ∨ 0 ≤ x ^ n) ∧
    (x = 0 ∨ x ^ n ≠ 0) ∧
    hlog (x ^ n) = n * hlog x :=
  by (suffices q0 : ∀ (x3 : ℝ), @And (@Or (x3 ^ n = 1) (@Not (@Eq ℝ (Int.cast n) 0))) (@And (@Or (x3 ^ n = 0) (@Or (¬x3 = 0) (@Eq ℝ (Int.cast n) 0))) ((x3 < 0 ∨ 0 ≤ x3 ^ n) ∧ (x3 = 0 ∨ ¬x3 ^ n = 0) ∧ Real.log
        (x3 ^ n) = Int.cast n * Real.log x3)) from (by
         set_option backward.isDefEq.respectTransparency false in
         have q4 := @instZPowHy._proof_1 ℝ Real.instDivInvMonoid.toZPow n x
         have q20 := @instMulHy._proof_1 ℝ Real.instMul (Int.cast n) (hlog x)
         have q31 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.tr_eq _ _ _ _ _ _ (@Transfer.tr_std q1 ℝ (Int.cast n)) (@Transfer.tr_std q1 ℝ 0) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0)
           (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Int.cast n) _ (fun i => Int.cast n) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ
           (Int.cast n)) :); have q29 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
           have q6 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q5) (@Transfer.tr_std q1 ℝ 1) :); have q8 := (Transfer.tr_or _ _ _ _ q6 (Transfer.tr_not _ _ q7) :); have q9 := (Transfer.tr_eq _ _ _ _ _ _
           (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q5) (@Transfer.tr_std q1 ℝ 0) :); have q10 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 ℝ 0) :); have q11 := (Transfer.tr_or _ _ _ _ (Transfer.tr_not _ _ q10) q7 :);
           have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q5 (@Transfer.tr_std q1 ℝ 0) :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q12 :);
           have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x ^ n :) _ (fun i => q2 i ^ n :) q14 (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q5) :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :);
           have q17 := (Transfer.tr_or _ _ _ _ q10 (Transfer.tr_not _ _ q9) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x ^ n :) _ (fun i => q2 i ^ n :) (@Transfer.Prog.models_empty q1)
           (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q5) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (x ^ n :)) _ q18 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 x) _ q5 :);
           have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog x) _ (fun i => Real.log (q2 i)) q21 q22 :); have q24 := (Transfer.tr_eq _ _ (hlog (x ^ n) :) _ _ _ q19 (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q23) :);
           have q25 := (Transfer.tr_and _ _ _ _ (Transfer.tr_or _ _ _ _ q13 q16) (Transfer.tr_and _ _ _ _ q17 q24) :); have q26 := (Transfer.tr_and _ _ _ _ (Transfer.tr_or _ _ _ _ q9 q11) q25 :); have q28 := (Transfer.finish _ _
           (Transfer.tr_and _ _ _ _ q8 q26) (fun (q27 : ShelfModel.Sample) => q0 (q2 q27)) :); (Transfer.doneBase q1 _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q29 :)
         exact Transfer.doneClose _ _ q31); clear x; intro x); exact Rules.zpow x n

theorem hzpow (x : ℝˢ) (n : ℤˢ) :
    (x ^ n = 1 ∨ (n : ℝˢ) ≠ 0) ∧
    (x ^ n = 0 ∨ x ≠ 0 ∨ (n : ℝˢ) = 0) ∧
    (x < 0 ∨ 0 ≤ x ^ n) ∧
    (x = 0 ∨ x ^ n ≠ 0) ∧
    hlog (x ^ n) = n * hlog x :=
  by (suffices q0 : ∀ (x3 : ℝ), ∀ (x4 : ℤ), @And (@Or (x3 ^ x4 = 1) (@Not (@Eq ℝ (Int.cast x4) 0))) (@And (@Or (x3 ^ x4 = 0) (@Or (¬x3 = 0) (@Eq ℝ (Int.cast x4) 0))) ((x3 < 0 ∨ 0 ≤ x3 ^ x4) ∧ (x3 = 0 ∨ ¬x3 ^ x4 = 0) ∧ Real.log
        (x3 ^ x4) = Int.cast x4 * Real.log x3)) from (by
         set_option backward.isDefEq.respectTransparency false in
         have q25 := @instMulHy._proof_1 ℝ Real.instMul (hintCast n) (hlog x)
         have q39 := fun (q1 : ShelfModel.Stage) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q37 := (fun
           (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q15 := (Transfer.tr_eq _ _ _ _ _ _ q3
           (@Transfer.tr_std q1 ℝ 0) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q6 (@Transfer.tr_std q1 ℝ 0) :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q17 :);
           have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 x) _ q6 :); have q35 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ n _ q4 q6 q5 :);
           have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℝ ℤ ZPow.toPow x n) _ q7 :); have q9 := (Transfer.tr_eq _ _ _ _ _ _ q8 (@Transfer.tr_std q1 ℝ 1) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
           (fixed ℤ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast n) _ q10 :); have q12 := (Transfer.tr_eq _ _ (hintCast n) _ _ _ q11
           (@Transfer.tr_std q1 ℝ 0) :); have q13 := (Transfer.tr_or _ _ _ _ q9 (Transfer.tr_not _ _ q12) :); have q14 := (Transfer.tr_eq _ _ _ _ _ _ q8 (@Transfer.tr_std q1 ℝ 0) :); have q16 := (Transfer.tr_or _ _ _ _
           (Transfer.tr_not _ _ q15) q12 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x ^ n :) _ (fun i => q2 i ^ q4 i :) q19 q8 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :);
           have q22 := (Transfer.tr_or _ _ _ _ q15 (Transfer.tr_not _ _ q14) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x ^ n :) _ (fun i => q2 i ^ q4 i :) (@Transfer.Prog.models_empty q1) q8 :);
           have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (x ^ n :)) _ q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast n) _ (fun i => Int.cast (q4 i))
           (@Transfer.Prog.models_empty q1) q11 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog x) _ (fun i => Real.log (q2 i)) q26 q27 :); have q29 := (Transfer.tr_eq _ _ (hlog (x ^ n) :) _ _ _ q24
           (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q28) :); have q30 := (Transfer.tr_and _ _ _ _ (Transfer.tr_or _ _ _ _ q18 q21) (Transfer.tr_and _ _ _ _ q22 q29) :); have q31 := (Transfer.tr_and _ _ _ _
           (Transfer.tr_or _ _ _ _ q14 q16) q30 :); have q33 := (fun (q32 : ShelfModel.Sample) => q0 (q2 q32) (q4 q32) :); have q34 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q13 q31) q33 :); (Transfer.doneBase q1 _ q34 :) :);
           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q37 :)
         exact Transfer.doneClose _ _ q39); clear x n; intro x n); exact Rules.zpow x n

theorem natGap (n : ℕ) :
    (n : ℝˢ) = 0 ∨ 1 ≤ (n : ℝˢ) :=
  by (suffices q0 : @Or (@Eq ℝ (Nat.cast n) 0) (@LE.le ℝ _ 1 (Nat.cast n)) from (by
         set_option backward.isDefEq.respectTransparency false in
         have q1 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast n)
         have q2 := Transfer.tr_eq _ _ _ _ _ _ q1 (@Transfer.tr_std ShelfModel.Stage.first ℝ 0)
         have q3 := @Transfer.Prog.models_empty ShelfModel.Stage.first
         have q4 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q3 (@Transfer.tr_std ShelfModel.Stage.first ℝ 1)
         have q5 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Nat.cast n) _ (fun i => Nat.cast n) q4 q1
         have q6 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5
         exact Transfer.finish _ _ (Transfer.tr_or _ _ _ _ q2 q6) (fun (q7 : ShelfModel.Sample) => q0))); exact Rules.natGap n

theorem hnatGap (n : ℕˢ) :
    (n : ℝˢ) = 0 ∨ 1 ≤ (n : ℝˢ) :=
  by (suffices q0 : ∀ (x2 : ℕ), @Or (@Eq ℝ (Nat.cast x2) 0) (@LE.le ℝ _ 1 (Nat.cast x2)) from (by
         set_option backward.isDefEq.respectTransparency false in
         have q14 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :); have q12 := (fun
           (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _
           (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q4 :); have q6 := (Transfer.tr_eq _ _ (hnatCast n) _ _ _ q5 (@Transfer.tr_std q1 ℝ 0) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i =>
           Nat.cast (q2 i)) q7 q5 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q8 :); have q11 := (Transfer.finish _ _ (Transfer.tr_or _ _ _ _ q6 q9) (fun (q10 : ShelfModel.Sample) => q0 (q2 q10)) :);
           (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q12 :)
         exact Transfer.doneClose _ _ q14); clear n; intro n); exact Rules.natGap n

theorem intGap (n : ℤ) :
    (n : ℝˢ) = 0 ∨ 1 ≤ (n : ℝˢ) ∨ (n : ℝˢ) ≤ -1 :=
  by (suffices q0 : @Or (@Eq ℝ (Int.cast n) 0) (@Or (@LE.le ℝ _ 1 (Int.cast n)) (@LE.le ℝ _ (Int.cast n) (-1))) from (by
         set_option backward.isDefEq.respectTransparency false in
         have q1 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Int.cast n)
         have q2 := Transfer.tr_eq _ _ _ _ _ _ q1 (@Transfer.tr_std ShelfModel.Stage.first ℝ 0)
         have q3 := @Transfer.Prog.models_empty ShelfModel.Stage.first
         have q4 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q3 (@Transfer.tr_std ShelfModel.Stage.first ℝ 1)
         have q5 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Int.cast n) _ (fun i => Int.cast n) q4 q1
         have q6 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5
         have q7 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Int.cast n) _ (fun i => Int.cast n) q3 q1
         have q8 := Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg 1) _ q4
         have q9 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (-1) _ (fun i => -1) q7 q8
         have q10 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9
         have q11 := Transfer.tr_or _ _ _ _ q2 (Transfer.tr_or _ _ _ _ q6 q10)
         exact Transfer.finish _ _ q11 (fun (q12 : ShelfModel.Sample) => q0))); exact Rules.intGap n

theorem hintGap (n : ℤˢ) :
    (n : ℝˢ) = 0 ∨ 1 ≤ (n : ℝˢ) ∨ (n : ℝˢ) ≤ -1 :=
  by (suffices q0 : ∀ (x2 : ℤ), @Or (@Eq ℝ (Int.cast x2) 0) (@Or (@LE.le ℝ _ 1 (Int.cast x2)) (@LE.le ℝ _ (Int.cast x2) (-1))) from (by
         set_option backward.isDefEq.respectTransparency false in
         have q19 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :);
           have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg 1) _ q7 :); have q17 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
           (fixed ℤ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast n) _ q4 :); have q6 := (Transfer.tr_eq _ _ (hintCast n) _ _ _ q5
           (@Transfer.tr_std q1 ℝ 0) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast n) _ (fun i => Int.cast (q2 i)) q7 q5 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q8 :);
           have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast n) _ (fun i => Int.cast (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (-1) _
           (fun i => -1) q10 q11 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q12 :); have q14 := (Transfer.tr_or _ _ _ _ q6 (Transfer.tr_or _ _ _ _ q9 q13) :); have q16 := (Transfer.finish _ _ q14 (fun
           (q15 : ShelfModel.Sample) => q0 (q2 q15)) :); (Transfer.doneBase q1 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q17 :)
         exact Transfer.doneClose _ _ q19); clear n; intro n); exact Rules.intGap n
