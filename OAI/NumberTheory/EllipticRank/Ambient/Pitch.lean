-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Drum
public import OAI.NumberTheory.EllipticRank.Ambient.Budget
public import OAI.NumberTheory.EllipticRank.Gate.Dial
public import OAI.NumberTheory.EllipticRank.Dense.Canopy

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

namespace Pitch

open NSA Growth ScaleSeq
open Geo (N0)
open StageSize (rolls)

abbrev N := EjN 75
abbrev n := QN 1000000000
def k := logUnit n * rolls

theorem log_unit (x : ℕˢ) :
    x - 1 ≤ (logUnit x : ℝˢ) * hlog 2 ∧ (logUnit x : ℝˢ) * hlog 2 ≤ x := by
  (suffices q0 : ∀ (x2 : ℕ), @And (@LE.le ℝ _ (Nat.cast x2 - 1) (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Nat.floor ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (Nat.cast x2) (@Real.log (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ
     (nat_lit 2) _ OAI.NumberTheory.RankCircuits.Square.base._proof_1)))))) (Real.log (Nat.cast (nat_lit 2))))) (@LE.le ℝ _ (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Nat.floor ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (Nat.cast x2) (@Real.log (@OfNat.ofNat ℝ
     (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ OAI.NumberTheory.RankCircuits.Square.base._proof_1)))))) (Real.log (Nat.cast (nat_lit 2)))) (Nat.cast x2)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := @instSubHy._proof_1 ℝ Real.instSub (hnatCast x) 1
      have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q11 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (logUnit x)) (hlog 2)
      have q12 := @hnatCast._proof_1 ℝ Real.instNatCast (logUnit x)
      have q28 := fun (q1 : ShelfModel.Stage) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :);
        have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q16 :); have q26 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ x _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast x) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast x) _ (fun i =>
        Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q7 (@Transfer.tr_std q1 ℝ 1) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (hnatCast x - 1) _ (fun i => Nat.cast (q2 i) - 1) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q8) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (logUnit._proof_2 x) _ q5 :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (logUnit x) _ (fun i => ⌊Nat.cast (q2 i) / Real.log 2⌋₊) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (hnatCast (logUnit x)) _ (fun i => Nat.cast ⌊Nat.cast (q2 i) / Real.log 2⌋₊) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q12 _ q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q15 q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (logUnit x) * hlog 2) _ (fun i => Nat.cast ⌊Nat.cast (q2 i) / Real.log 2⌋₊ * Real.log
        (Nat.cast 2)) q9 (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q18) :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast
        (logUnit x) * hlog 2) _ (fun i => Nat.cast ⌊Nat.cast (q2 i) / Real.log 2⌋₊ * Real.log (Nat.cast 2)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) (fixed ℝ) _ (hnatCast x) _ (fun i => Nat.cast (q2 i)) q21 q6 :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q22 :); have q25 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q20 q23) (fun
        (q24 : ShelfModel.Sample) => q0 (q2 q24)) :); (Transfer.doneBase q1 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :)
      exact Transfer.doneClose _ _ q28); clear x; intro x)
  have a := Nat.floor_le (show (0:ℝ) ≤ x / Real.log 2 by positivity)
  have b := Nat.lt_floor_add_one ((x:ℝ)/Real.log 2)
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                      have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q5 := Cash.Proof.pre (Nat.cast x) 1 (Cash.Proof.pre (Real.log 2)⁻¹ 1 Cash.Proof.eps)
                      let q6 := Cash.Proof.pre (Real.log (Nat.cast 2)) 1 q5
                      let q7 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                      let q8 : ℝ := max (Int.cast ⌊Nat.cast x / Real.log 2⌋) 0
                      let q9 := Cash.Proof.pre q8 1 (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 Cash.Proof.eps)
                      let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                      let q11 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 Cash.Proof.eps)) (Cash.Proof.node q7 q10)
                      have q12 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 Cash.Proof.eps)
                      have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
                      have q14 := @Cash.Proof.preR ℝ _ (Real.log (Nat.cast 2)) q5 Cash.Proof.eps q5 1 (@Cash.Proof.epsR ℝ q3 q5)
                      have q15 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q14 (@Eq.refl Bool true)
                      have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q8 _ _ _ 1 q12) (@Eq.refl Bool true)
                      have q17 := Cash.Proof.mulL _ _ _ _ _ _ q15 q16 (@Cash.Proof.aj ℝ q3 q7 q10)
                      have q18 := Cash.Proof.mulL _ _ _ _ _ _ q13 q17 (@Cash.Proof.aj ℝ _ _ _)
                      have q19 := Eq.trans (Cash.Rules.realNFloor (Nat.cast x / Real.log 2)) (@Eq.trans ℝ _ q8 _ (@Cash.Rules.castIntToNat ℝ _ _) (@Cash.Proof.normAtom ℝ _ q8))
                      have q20 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                      have q21 := Cash.Proof.normAdd _ _ _ _ _ q19 (@Cash.Proof.normOne ℝ q3) q20
                      have q22 := @Cash.Rules.div_rule ℝ q3 (Nat.cast x) (Real.log 2)
                      have q23 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (Real.log 2)⁻¹ 1 Cash.Proof.eps)
                      have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast x) _ _ _ 1 q23) rfl
                      let q25 : ℝ := Cash.Proof.pre (Nat.cast x) 1 Cash.Proof.eps
                      let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
                      have q27 := @Cash.Proof.normMul ℝ _ (Nat.cast x) ((Real.log 2)⁻¹) q26 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Real.log 2)⁻¹ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (@Cash.Proof.normAtom ℝ q3 (Nat.cast x))
                        (@Cash.Proof.normAtom ℝ q3 ((Real.log 2)⁻¹)) q24
                      have q28 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q29 := @Cash.Proof.normNeg ℝ _ (Nat.cast x / Real.log 2) (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5) (Eq.trans q22 q27) q28
                      have q30 := Cash.Proof.normSub _ _ _ _ _ q21 q29 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                      have q31 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q30 b
                      have q32 := @Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
                      have q33 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                      have q34 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q35 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                      have q36 := Cash.L.log2Upper _ _ q33 (Cash.Proof.left1 _ _ _ _ _ q34 q35)
                      have q37 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q38 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                      have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q38 rfl
                      have q40 := Cash.Proof.mulL _ _ _ _ _ _ q37 q39 (@Cash.Proof.aj ℝ _ _ _)
                      have q41 := Cash.L.posScaleD _ _ _ 1 q32 q40 (Cash.L.packD _ _ q36)
                      have q42 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q41
                      have q43 := @Cash.Proof.hpos ℝ q3 (⟨2402265100367121, 0, 49999999⟩) rfl
                      have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨2402265100367121, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨0, 69314718, 0⟩) q38 rfl
                      have q46 := Cash.Proof.mulL _ _ _ _ _ _ q44 q45 (@Cash.Proof.aj ℝ _ _ _)
                      have q47 := Cash.L.packD _ _ (@Cash.L.linkSame ℝ _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.normAtom ℝ _ _)) q33 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q34 (@Cash.Proof.azr ℝ _ _)))
                      have q48 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 69314718, 0⟩) (⟨0, 1, 0⟩) (⟨0, 69314719, 0⟩) rfl
                      have q49 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2402265100367121, 0, 49999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 Cash.Proof.eps))
                      have q50 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨2402265100367121, 0, 49999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 Cash.Proof.eps))) (Cash.Proof.leaf
                        ⟨0, 69314719, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have q51 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q42 q43 q46) (Cash.L.unpackD _ _ q47) (Cash.Proof.both _ _ _ _ _ _ _ q49 q48 q50)
                      have q52 := @Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
                      have q53 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                      have q54 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have q55 := Cash.L.log2Lower _ _ q33 (Cash.Proof.left0 _ _ _ _ _ q53 q54)
                      have q56 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q57 := Cash.Proof.both _ _ _ _ _ _ _ q53 q56 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q58 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q38 rfl
                      have q60 := Cash.Proof.mulL _ _ _ _ _ _ q58 q59 (@Cash.Proof.aj ℝ _ _ _)
                      have q61 := Cash.L.posScaleD _ _ _ 2 q52 q60 (Cash.L.negD _ _ 1 q57 (Cash.L.packD _ _ q55))
                      have q62 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q63 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                      have q64 := Cash.Proof.both _ _ _ _ _ _ _ q62 q63 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q65 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q64 q61)
                      have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨0, 2402265100367121, 49999999⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q67 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨69314719, 0, 0⟩) q38 rfl
                      have q68 := Cash.Proof.mulL _ _ _ _ _ _ q66 q67 (@Cash.Proof.aj ℝ _ _ _)
                      have q69 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q51 (Cash.Proof.hmul _ _ _ _ _ q65 q43 q68) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
                        (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
                      have q71 := fun (q2 : Cash.L.D q11 6) => Cash.L.Product.conflict _ _ _ q18 1 1 _ (Cash.L.packD _ _ q31) (Cash.L.packD _ Cash.Proof.Kind.gt q69) q2 rfl
                      have q72 := @Cash.L.unpackD ℝ q3 q11 Cash.Proof.Kind.gt (Cash.L.refute _ _ q71)
                      have q73 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 Cash.Proof.eps)
                      have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q73 rfl
                      have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                      have q76 := Cash.Proof.mulL _ _ _ _ _ _ q74 q75 (@Cash.Proof.aj ℝ _ _ _)
                      have q77 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ q47) q76
                      have q78 := @Cash.Proof.hpos ℝ q3 (⟨1063470849632879, 0, 49999999⟩) rfl
                      have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1063470849632879, 0, 49999999⟩) (⟨1063470849632879, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1063470849632879, 0, 49999999⟩) (⟨0, 30685282, 0⟩) q38 rfl
                      have q81 := Cash.Proof.mulL _ _ _ _ _ _ q79 q80 (@Cash.Proof.aj ℝ _ _ _)
                      have q82 := @Cash.Proof.aLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 30685282, 0⟩) (⟨1, 0, 0⟩) (⟨0, 30685281, 0⟩) rfl
                      have q83 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1063470849632879, 0, 49999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 Cash.Proof.eps))
                      have q84 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1063470849632879, 0, 49999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 Cash.Proof.eps))) (Cash.Proof.leaf
                        ⟨0, 30685281, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                      have q85 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q42 q78 q81) q77 (Cash.Proof.both _ _ _ _ _ _ _ q83 q82 q84)
                      let q87 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q25)
                      let q88 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                      let q89 := Cash.Proof.node q88 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 (Cash.Proof.pre (Real.log 2)⁻¹ 1 Cash.Proof.eps)))
                      let q90 := Cash.Proof.node q87 q89
                      have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q25) rfl
                      have q93 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q25)
                      have q94 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 (Cash.Proof.pre (Real.log 2)⁻¹ 1 Cash.Proof.eps))
                      have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q94 (@Eq.refl Bool true)
                      have q96 := Cash.Proof.preR (Real.log (Nat.cast 2)) _ _ _ 1 (Cash.Proof.preL (Nat.cast x) _ _ _ 1 q23)
                      have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q96 (@Eq.refl Bool true)
                      have q98 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 (Cash.Proof.pre (Real.log 2)⁻¹ 1 Cash.Proof.eps))) q88
                      have q99 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q91 q92 q93) (Cash.Proof.mulL _ _ _ _ _ _ q95 q97 q98) (@Cash.Proof.aj ℝ q3 q87 q89)
                      have q101 := And.right (@Cash.Rules.inv_rule ℝ q3 (Real.log 2))
                      have q103 := @Cash.Proof.normAtom ℝ q3 (Real.log (Nat.cast 2))
                      have q104 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q105 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 Cash.Proof.eps))
                      have q106 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q103 q104) q105
                      have q109 := fun (q102 : Real.log 2 = 0) => have q107 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q106 q102 :); have q108 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q107) (@Cash.L.negD ℝ _ _ _ 3 q104
                        (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true) (Cash.L.packD _ Cash.Proof.Kind.gt q69))) :); (Cash.L.botD _ q108 :)
                      have q111 := Cash.Proof.preL (Real.log (Nat.cast 2)) _ _ _ 1 q23
                      have q112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q111 rfl
                      have q113 := Cash.Proof.normMul _ _ _ _ _ q103 (@Cash.Proof.normAtom ℝ q3 ((Real.log 2)⁻¹)) q112
                      have q114 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 (Cash.Proof.pre (Real.log 2)⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q115 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q113 q114) (@Cash.Proof.aj ℝ _ _ _)
                      have q120 := fun (q100 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 (Cash.Proof.pre
                        (Real.log 2)⁻¹ 1 Cash.Proof.eps)))) 3) => have q118 := (fun (q110 : Real.log 2 * (Real.log 2)⁻¹ = 1) => have q116 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q115 q110 :); have q117 := (Cash.L.intersect _ 4 _
                        (Cash.L.packD _ _ q116) q100 :); (Cash.L.botD _ q117 :) :); (Or.elim (And.right (And.right (And.right q101))) q109 q118 :)
                      have q122 := fun (q86 : Cash.L.D q90 3) => Cash.L.Product.conflict _ _ _ q99 _ _ _ (@Cash.L.topD ℝ q3 q87) (Cash.L.refute _ _ q120) q86 rfl
                      have q123 := @Cash.L.unpackD ℝ q3 q90 Cash.Proof.Kind.eq (Cash.L.refute _ _ q122)
                      have q124 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 (Cash.Proof.pre
                        (Real.log 2)⁻¹ 1 Cash.Proof.eps)))) Cash.Proof.Kind.eq (Cash.L.refute _ _ q120)
                      have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q126 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 (Cash.Proof.pre (Real.log 2)⁻¹ 1 Cash.Proof.eps))
                      have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q126 (@Eq.refl Bool true)
                      have q128 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 (Cash.Proof.pre (Real.log 2)⁻¹ 1 Cash.Proof.eps)))
                      have q129 := Cash.Proof.heqMul _ _ _ q124 (Cash.Proof.mulL _ _ _ _ _ _ q125 q127 q128)
                      have q130 := Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.realNFloor _) (@Eq.trans ℝ _ q8 _ (@Cash.Rules.castIntToNat ℝ _ _) (@Cash.Proof.normAtom ℝ _ q8))) q103 q16
                      have q131 := @Cash.Proof.cLeaf ℝ q3 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q132 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q26 _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast x)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q62) (@Cash.Proof.ajs ℝ _ q26 _))
                        (Cash.Proof.normNeg _ _ _ q130 q131) (@Cash.Proof.aj ℝ _ _ _)
                      have q134 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q135 := @Cash.Proof.cLeaf ℝ q3 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q136 := Cash.Proof.both _ _ _ _ _ _ _ q134 q135 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q137 := @Cash.Proof.cLeaf ℝ q3 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q138 := Cash.Proof.both _ _ _ _ _ _ _ q136 q137 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q139 := @Cash.Proof.cLeaf ℝ q3 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q140 := Cash.Proof.both _ _ _ _ _ _ _ q62 q139 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q141 := Cash.Proof.both _ _ _ _ _ _ _ q140 q131 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      let q143 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                      have q145 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                      have q146 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q26
                      have q147 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 (Cash.Proof.pre (Real.log 2)⁻¹ 1 Cash.Proof.eps))) q143
                      let q148 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 (Cash.Proof.pre (Real.log 2)⁻¹ 1 Cash.Proof.eps))) q143
                      have q149 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q26) q148
                      have q150 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q145 q146) q147 q149
                      have q151 := @Cash.Proof.hpos ℝ q3 (⟨1063470799632879, 0, 49999999⟩) rfl
                      have q152 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1063470799632879, 0, 49999999⟩) (⟨0, 1063470799632879, 49999999⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                      have q153 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1063470799632879, 0, 49999999⟩) (⟨30685281, 0, 0⟩) q38 rfl
                      have q154 := Cash.Proof.mulL _ _ _ _ _ _ q152 q153 (@Cash.Proof.aj ℝ _ _ _)
                      have q155 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨0, 1063470799632879, 49999999⟩) (⟨0, 2, 0⟩) (⟨0, 1063470899632879, 49999999⟩) rfl
                      have q156 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1063470899632879, 49999999⟩ Cash.Proof.eps) q26
                      have q157 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨30685281, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q148
                      have q158 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1063470899632879, 49999999⟩ Cash.Proof.eps) q26) (Cash.Proof.node (Cash.Proof.leaf ⟨30685281, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                        ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q148)
                      have q159 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q155 q156) q157 q158
                      have q161 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1063470899632879, 49999999⟩) (⟨0, 1063470849632879, 49999999⟩) rfl
                      have q162 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨0, 1063470849632879, 49999999⟩ Cash.Proof.eps)
                      have q163 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 (Cash.Proof.pre (Real.log 2)⁻¹ 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q164 := Cash.Proof.right0 _ _ _ _ _ q163 (@Cash.Proof.azl ℝ q3 q143)
                      have q165 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨30685281, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q143
                      have q166 := @Cash.Proof.aj ℝ q3 q88 (Cash.Proof.node (Cash.Proof.leaf ⟨30685281, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q143)
                      have q167 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q164 q165) q166
                      have q168 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q161 q139 q162) q167 (@Cash.Proof.aj ℝ _ _ _)
                      have q170 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1063470849632879, 0, 49999999⟩) (⟨0, 1063470849632879, 49999999⟩) rfl
                      have q171 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 30685281, 0⟩) (⟨30685281, 0, 0⟩) rfl
                      have q172 := Cash.Proof.right0 _ _ _ _ _ q171 (@Cash.Proof.azl ℝ q3 q143)
                      have q173 := Cash.Proof.right1 _ _ _ _ _ q172 (@Cash.Proof.aj ℝ q3 q88 q143)
                      have q174 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 Cash.Proof.eps)) (Cash.Proof.node q88 q143)
                      have q175 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q170 q105) q173 q174
                      have q178 := fun (q1 : ¬Nat.cast x - 1 ≤ Nat.cast ⌊Nat.cast x / Real.log 2⌋₊ * Real.log (Nat.cast 2)) => have q133 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q132 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                        have q142 := (Cash.L.negD _ _ 2 q141 (Cash.L.negD _ _ 1 q138 (Cash.L.packD _ _ q133)) :); have q144 := (@Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
                        ⟨0, 1, 0⟩ Cash.Proof.eps) q26) q143) Cash.Proof.Kind.gt q142 :); have q160 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q65 q151 q154)
                        (Cash.Proof.hadd _ _ _ _ _ q129 q144 q150) q159 :); have q169 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q123 q160 q168 :);
                        have q176 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q85 q169 q175 :); have q177 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q72 q176 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q104
                        (@Cash.Proof.both ℝ _ q7 q10 q88 q143 _ _ _ (@Cash.Proof.cLeaf ℝ _ q6 _ _ (@Eq.refl Bool true)) q131 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q177 :)
                      exact Classical.byContradiction q178)
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                      let q4 : ℝ := max (Int.cast ⌊Nat.cast x / Real.log 2⌋) 0
                      let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)
                      let q6 := Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps
                      let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                      have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast x) 1 (Cash.Proof.pre (Real.log 2)⁻¹ 1 Cash.Proof.eps))
                      let q10 := Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps
                      let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                      let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 Cash.Proof.eps))
                      let q15 : ℝ := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast x) 1 Cash.Proof.eps)
                      have q16 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast x) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q17 := Cash.Proof.left1 _ _ _ _ _ q16 (@Cash.Proof.azr ℝ q3 q14)
                      have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast x)) q18 (@Cash.Proof.azr ℝ q3 q15)
                      have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 (@Cash.Rules.natNonneg ℝ q3 x)
                      have q21 := @Cash.Proof.normAtom ℝ q3 (Real.log (Nat.cast 2))
                      have q22 := Eq.trans (Cash.Rules.realNFloor (Nat.cast x / Real.log 2)) (@Eq.trans ℝ _ q4 q5 (@Cash.Rules.castIntToNat ℝ _ _) (@Cash.Proof.normAtom ℝ _ q4))
                      have q23 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 Cash.Proof.eps)
                      have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q4 _ _ _ 1 q23) rfl
                      have q25 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast x) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast x)) q25
                      have q27 := @Cash.Proof.aj ℝ q3 q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast x) 1 Cash.Proof.eps))
                      have q28 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q22 q21 q24) q26 q27
                      let q30 := Cash.Proof.pre (Cash.L.Lg q15) 1 Cash.Proof.eps
                      have q31 := @Cash.Proof.cLeaf ℝ q3 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q32 := Cash.Proof.pre (Cash.L.Lg q14) 1 Cash.Proof.eps
                      have q33 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q32)
                      let q34 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (Cash.Proof.leaf ⟨0, 1, 0⟩ q30)
                      have q37 := @Cash.L.topD ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 Cash.Proof.eps))
                      have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q4) q18 (@Cash.Proof.azr ℝ q3 q5)
                      have q41 := @Cash.Rules.max_rule ℝ q3 (Int.cast ⌊Nat.cast x / Real.log 2⌋) 0
                      have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q40 (And.left (And.right q41))
                      have q44 := @Cash.Rules.div_rule ℝ q3 (Nat.cast x) (Real.log 2)
                      have q45 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (Real.log 2)⁻¹ 1 Cash.Proof.eps)
                      have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast x) _ _ _ 1 q45) rfl
                      have q47 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast x)) (@Cash.Proof.normAtom ℝ q3 ((Real.log 2)⁻¹)) q46
                      have q48 := Eq.trans (Cash.Rules.realNFloor (Nat.cast x / Real.log 2)) (@Eq.trans ℝ _ q4 q5 (@Cash.Rules.castIntToNat ℝ _ _) (@Cash.Proof.normAtom ℝ q3 q4))
                      have q49 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q50 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans q44 q47) (Cash.Proof.normNeg _ _ _ q48 q49) (@Cash.Proof.ajs ℝ _ q9 _)
                      have q51 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q50 a
                      have q52 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q53 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast x) 1 (Cash.Proof.pre (Real.log 2)⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q54 := Cash.Proof.both _ _ _ _ _ _ _ q52 q53 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q55 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast x) 1 (Cash.Proof.pre (Real.log 2)⁻¹ 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q56 := Cash.Proof.both _ _ _ _ _ _ _ q49 q55 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q57 := Cash.L.negD _ _ 6 q56 (Cash.L.negD _ _ 5 q54 (Cash.L.packD _ _ q51))
                      have q58 := Cash.Proof.left0 _ _ _ _ _ q52 (@Cash.Proof.azl ℝ q3 q9)
                      have q59 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q60 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
                      have q61 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q62 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q63 := Cash.Proof.both _ _ _ _ _ _ _ q61 q62 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      let q68 := Cash.Proof.node q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q32) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Real.log (Real.log 2)) 1 Cash.Proof.eps)))
                      have q69 := @Cash.Proof.normAtom ℝ q3 (Real.log (Real.log 2))
                      have q70 := @Cash.Proof.aj ℝ q3 q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Real.log (Real.log 2)) 1 Cash.Proof.eps))
                      have q71 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Real.log (Real.log 2)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q72 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q32)
                      have q73 := Cash.Proof.both _ _ _ _ _ _ _ q59 (Cash.Proof.left1 _ _ _ _ _ q71 q33) q72
                      have q74 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q5) (Cash.L.linkGiven _ _ _ q21 q69) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q14) q24 q70 q73
                      have q76 := @Cash.Proof.cLeaf ℝ q3 q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q77 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Real.log (Real.log 2)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q78 := Cash.Proof.both _ _ _ _ _ _ _ q76 q77 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q79 := Cash.Proof.both _ _ _ _ _ _ _ q61 q78 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      let q84 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Real.log (Real.log 2)⁻¹) 1 Cash.Proof.eps)) q11) (Cash.Proof.leaf ⟨1, 0, 0⟩ q30)
                      have q85 := @Cash.Proof.normAtom ℝ q3 (Real.log (Real.log 2)⁻¹)
                      have q86 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ q21 q21 (@Cash.Proof.normAtom ℝ q3 ((Real.log 2)⁻¹))) q85
                      have q87 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Real.log (Real.log 2)⁻¹) 1 Cash.Proof.eps))
                      have q88 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Real.log (Real.log 2)⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q89 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
                      have q90 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q88 q60) q31 q89
                      have q91 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q15) q86 (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q9) q46 q87 q90
                      have q96 := @Cash.Proof.cLeaf ℝ q3 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q97 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Real.log (Real.log 2)⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q98 := Cash.Proof.both _ _ _ _ _ _ _ q97 q62 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q99 := Cash.Proof.both _ _ _ _ _ _ _ q98 q96 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                      have q107 := And.right (@Cash.Rules.inv_rule ℝ q3 (Real.log 2))
                      have q113 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q114 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log (Nat.cast 2)) 1 Cash.Proof.eps))
                      have q115 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q21 q113) q114
                      have q128 := And.right (And.right (Cash.L.Rules.inv (Real.log 2)))
                      have q129 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ _ _ _ q69 q77) (@Cash.Proof.normNeg ℝ _ _ _ _ q85 q97) (@Cash.Proof.ajs ℝ _ _ _)) q128
                      have q130 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q88 q71 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (Cash.L.packD _ _ q129)
                      have q131 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Real.log (Real.log 2)⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Real.log
                        (Real.log 2)) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq q130
                      have q132 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Real.log (Real.log 2)) 1 Cash.Proof.eps)
                      have q133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q132 rfl
                      have q134 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Real.log (Real.log 2)⁻¹) 1 Cash.Proof.eps)
                      have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q134 (@Eq.refl Bool true)
                      have q136 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log (Real.log 2)⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log (Real.log 2)) 1 Cash.Proof.eps))
                      have q137 := Cash.Proof.heqMul _ _ _ q131 (Cash.Proof.mulL _ _ _ _ _ _ q135 q133 q136)
                      have q139 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ q11 _ q7 _ (@Cash.Proof.left1 ℝ _ q7 _ _ _ q7 q97 (@Cash.Proof.azr ℝ _ q7)) (@Cash.Proof.aj ℝ _ q7 q11)) (@Cash.Proof.both ℝ _ _ _ q34 _ _ _ _
                        (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q76 q96 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) q77 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)
                      have q142 := fun (q1 : ¬Nat.cast ⌊Nat.cast x / Real.log 2⌋₊ * Real.log (Nat.cast 2) ≤ Nat.cast x) => have q29 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q28 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q36 := (fun
                        (q13 : Cash.L.D q14 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q14) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q15) q17 (Cash.Proof.left1 _ _ _ _ _ q31 q33) _ 5 1 _ q13
                        (Cash.L.packD _ _ q20) (Cash.L.packD _ _ q29) (@Cash.L.topD ℝ q3 q34) (@Eq.refl Bool true) :); have q39 := (fun (q12 : Cash.L.D q5 4) => Cash.L.Product.conflict _ _ _ q24 _ _ _ q12 q37 (Cash.L.refute _ _ q36)
                        (@Eq.refl Bool true) :); have q43 := (Cash.L.intersect _ _ 5 (Cash.L.refute _ _ q39) (Cash.L.packD _ _ q42) :); have q65 := (fun (q2 : Cash.L.D (Cash.Proof.node q7 q11) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                        (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q9) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q5) q58 (Cash.Proof.left0 _ _ _ _ _ q59 q60) _ _ 5 2 (@Cash.L.topD ℝ q3 q9) q43 q57 (Cash.L.negD _ _ _ q63 q2)
                        (@Eq.refl Bool true) :); have q66 := (@Cash.L.unpackD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q63 (Cash.L.refute _ _ q65)) :);
                        have q75 := (@Cash.L.weaken ℝ _ q14 1 3 rfl (Cash.L.refute _ _ q36) :); have q81 := (fun (q67 : Cash.L.D q68 3) => Cash.L.orClash _ _ _ _ q74 q75 (Cash.L.negD _ _ _ q79 q67) :);
                        have q82 := (@Cash.L.unpackD ℝ q3 q68 Cash.Proof.Kind.eq (Cash.L.refute _ _ q81) :); have q94 := (fun (q92 : Cash.L.D q9 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q9)
                        (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q5) q58 (Cash.Proof.left0 _ _ _ _ _ q59 q60) _ _ 5 7 q92 q43 q57 (@Cash.L.negD ℝ _ _ _ 7 q63 (@Cash.L.topD ℝ _ _)) rfl :); have q95 := (@Cash.L.weaken ℝ _ q9 1 3 rfl
                        (Cash.L.refute _ _ q94) :); have q101 := (fun (q83 : Cash.L.D q84 3) => Cash.L.orClash _ _ _ _ q91 q95 (Cash.L.negD _ _ _ q99 q83) :); have q102 := (@Cash.L.unpackD ℝ q3 q84 Cash.Proof.Kind.eq
                        (Cash.L.refute _ _ q101) :); have q103 := (Cash.Proof.hadd _ _ _ _ _ q82 q102 (@Cash.Proof.both ℝ _ q7 _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ q11 q7 _ _ (@Cash.Proof.aj ℝ _ q7 _) (@Cash.Proof.aj ℝ _ _ q11))
                        (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q119 := (fun (q117 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Real.log
                        (Nat.cast 2)) 1 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ q24 _ _ _ q43 q117 (Cash.L.refute _ _ q36) rfl :); have q121 := (fun (q112 : Real.log 2 ≤ 0) =>
                        have q116 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q115 q112 :); have q120 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q116) (Cash.L.negD _ _ _ q113 (Cash.L.refute _ _ q119)) :); (Cash.L.botD _ q120 :) :);
                        have q122 := (fun (q106 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Real.log 2)⁻¹ 1 Cash.Proof.eps)) 6) => have q111 := (fun (q108 : 0 < (Real.log 2)⁻¹) =>
                        have q109 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 ((Real.log 2)⁻¹)) q18 (@Cash.Proof.azr ℝ _ _)) q108 :); have q110 := (Cash.L.intersect _ 1 _
                        (Cash.L.packD _ _ q109) q106 :); (Cash.L.botD _ q110 :) :); (Or.elim (And.left (And.right q107)) q111 q121 :) :); have q124 := (fun (q105 : Cash.L.D q15 6) => Cash.L.Product.conflict _ _ _ q46 _ _ _ q105
                        (Cash.L.refute _ _ q122) (Cash.L.refute _ _ q94) rfl :); have q126 := (fun (q104 : Cash.L.D q34 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q14)
                        (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q15) q17 (Cash.Proof.left1 _ _ _ _ _ q31 q33) _ _ 1 _ (@Cash.L.topD ℝ q3 q14) (Cash.L.refute _ _ q124) (Cash.L.packD _ _ q29) q104 rfl :);
                        have q127 := (@Cash.L.unpackD ℝ q3 q34 Cash.Proof.Kind.gt (Cash.L.refute _ _ q126) :); have q138 := (Cash.Proof.hadd _ _ _ _ _ q127 q137 (@Cash.Proof.right1 ℝ _ _ _ q34 _ _ (@Cash.Proof.aj ℝ _ q34 _)
                        (@Cash.Proof.aj ℝ _ _ _)) :); have q140 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q103 q138 q139 :); have q141 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q66 q140
                        (@Cash.Proof.both ℝ _ _ _ q7 q11 _ _ _ q59 (@Cash.Proof.cLeaf ℝ _ q10 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q141 :)
                      exact Classical.byContradiction q142))

def W := (k : ℝˢ) * hlog 2 / n

theorem offset :
    (rolls : ℝˢ) / 2 ≤ W ∧ W ≤ rolls := by
  have a : 2 ≤ (n : ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                               let q5 := Q 1000000000
                               have q6 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => 2) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => Tropic.Op.sub q4 2 (hnatCast n)))
                                                                    (Tropic.fork q4 3 (fun h => hnatCast n) (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (hnatCast n) q5) fun h => q5)) }) 2 (Tropic.Op.sub q4 2 (hnatCast n)) 15 rfl rfl
                               have q7 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => 2) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => Tropic.Op.sub q4 2 (hnatCast n)))
                                                                    (Tropic.fork q4 3 (fun h => hnatCast n) (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (hnatCast n) q5) fun h => q5)) }) 3 (hnatCast n) 15 rfl rfl
                               have q8 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => 2) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => Tropic.Op.sub q4 2 (hnatCast n)))
                                                                    (Tropic.fork q4 3 (fun h => hnatCast n) (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (hnatCast n) q5) fun h => q5)) }) 0 2 15 rfl rfl
                               have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q4 2 (hnatCast n))
                               have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 15 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 5 q5 15 rfl rfl) _ _ q7 (@Tropic.Op.subRow q4 _ q5))
                               have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q10
                               have q12 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q4 _ _ _ q8 _ _ (@Tropic.spot_intro q4 _ 1 _ 15 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2))
                               have q13 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q11)
                               have q14 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => 2) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => Tropic.Op.sub q4 2 (hnatCast n)))
                                                                     (Tropic.fork q4 3 (fun h => hnatCast n) (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (hnatCast n) q5) fun h => q5)) }) 1 (Tropic.Step.one q4) 15 rfl rfl
                               have q15 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) q5 (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                               have q16 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q15) 2
                               have q21 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => 2) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => Tropic.Op.sub q4 2 (hnatCast n)))
                                                                     (Tropic.fork q4 3 (fun h => hnatCast n) (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (hnatCast n) q5) fun h => q5)) }) 4 (Tropic.Op.sub q4 (hnatCast n) q5) 15 rfl rfl
                               have q22 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q5) (@QN_cast _))
                               have q26 := fun (q1 : @Not (@LE.le (Hy ℝ) _ 2 (hnatCast n))) => have q19 := (fun (q17 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 2 (hnatCast n))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _)
                                 (@Tropic.Step.sign_cover q4 _ q17)) :); have q20 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q6 (Classical.byContradiction q19) :); have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) q20
                                 (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q21 q22) :); have q24 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q13 _ q16) _ q23 :);
                                 (Tropic.Lin.finish q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => 2) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => Tropic.Op.sub q4 2 (hnatCast n))) (Tropic.fork q4 3
                                    (fun h => hnatCast n) (Tropic.fork q4 4 (fun h => Tropic.Op.sub q4 (hnatCast n) q5) fun h => q5)) }) true q5 true (Tropic.Pack.spot (Nat.pow 15 5)) (@Tropic.spot_intro _ _ 5 _ 15 rfl rfl)
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 15 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 15 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))))
                                    (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 4)))) q24 0
                                    (@Tropic.checked q4 _ _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q5) (@And.left _ _ (@Q_large _))) :)
                               exact Classical.byContradiction q26)
  unfold W k
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 : (Hy ℝ) := hnatCast rolls
                      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q4 := hlog 2
                      let q5 : (Hy ℝ) := hnatCast n
                      have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q8 : (Cash.Proof.Setup (Hy ℝ)) := { f := instFieldHy, o := instLinearOrderHy, h := q7 }
                      let q9 : (Hy ℝ) := hnatCast (logUnit n)
                      let q10 := Cash.Proof.pre q4 1 Cash.Proof.eps
                      let q11 := Cash.Proof.pre q9 1 (Cash.Proof.pre q2 1 q10)
                      let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                      let q13 := q5⁻¹
                      let q14 := Cash.Proof.pre q13 1 Cash.Proof.eps
                      let q15 := Cash.Proof.pre q9 2 (Cash.Proof.pre q2 1 (Cash.Proof.pre q4 2 q14))
                      let q16 := Cash.Proof.leaf ⟨0, 2, 0⟩ q15
                      let q17 := Cash.Proof.node q12 q16
                      have q18 := Cash.Proof.preB q9 _ _ _ 1 1 (@Cash.Proof.preL _ _ q2 _ q10 _ 1 (@Cash.Proof.preB _ _ q4 q14 _ q14 1 1 (@Cash.Proof.epsR _ _ q14)))
                      have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
                      have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.preR _ _ q9 _ q10 _ 1 (@Cash.Proof.preL _ _ q2 _ q10 q10 1 (@Cash.Proof.epsL _ _ q10))) rfl
                      have q21 := Cash.Proof.mulL _ _ _ _ _ _ q19 q20 (@Cash.Proof.ajs _ _ _ _)
                      have q22 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Hy ℝ) q8 Cash.Proof.eps) rfl
                      have q23 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (Hy ℝ) q8 2) q22
                      let q24 := Cash.Proof.pre q2 1 Cash.Proof.eps
                      have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q24) rfl
                      have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q8 q2) q23 q25
                      have q27 := Eq.trans (@Cash.Rules.div_rule (Hy ℝ) q8 q2 2) q26
                      have q28 := Cash.Proof.preL q9 _ _ _ 1 (@Cash.Proof.epsL (Hy ℝ) q8 q24)
                      have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                      have q30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q8 q9) (@Cash.Proof.normAtom (Hy ℝ) q8 q2) q29
                      have q31 := Eq.trans (Cash.NSARules.nat_mul (logUnit n) rolls) q30
                      have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL _ _ q9 q24 q10 _ 1 (@Cash.Proof.preL _ _ q2 _ q10 q10 1 (@Cash.Proof.epsL _ _ q10))) rfl
                      have q33 := Cash.Proof.normMul _ _ _ _ _ q31 (@Cash.Proof.normAtom (Hy ℝ) q8 q4) q32
                      have q34 := Cash.Proof.preL q9 _ _ _ 1 (@Cash.Proof.preL _ _ q2 q10 q14 _ 1 (@Cash.Proof.preL _ _ q4 _ q14 q14 1 (@Cash.Proof.epsL _ _ q14)))
                      have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                      have q36 := Cash.Proof.normMul _ _ _ _ _ q33 (@Cash.Proof.normAtom (Hy ℝ) q8 q13) q35
                      let q37 := Cash.Proof.pre q4 1 q14
                      let q38 := Cash.Proof.pre q9 1 (Cash.Proof.pre q2 1 q37)
                      have q39 := @Cash.Proof.cLeaf (Hy ℝ) q8 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q40 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule _ _ _ q5) q36) q39
                      have q41 := Cash.Proof.normSub _ _ _ _ _ q27 q40 (@Cash.Proof.ajs _ _ _ _)
                      have q43 := @Cash.Proof.cLeaf (Hy ℝ) q8 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q44 := @Cash.Proof.cLeaf (Hy ℝ) q8 q24 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                      let q45 := Cash.Proof.leaf ⟨1, 0, 1⟩ q24
                      let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
                      have q47 := @Cash.Proof.both (Hy ℝ) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q38) q45 q46 (Cash.Proof.leaf ⟨0, 1, 1⟩ q24) Cash.Proof.z Cash.Proof.z Cash.Proof.z q43 q44 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      let q49 := Cash.Proof.pre q9 1 q10
                      let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
                      have q51 := @Cash.L.linkAtom (Hy ℝ) q8 Cash.L.HRules.hyperLaw q50
                      let q53 : (Hy ℝ) := Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps
                      let q54 := Cash.Proof.pre q5 1 Cash.Proof.eps
                      let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
                      have q56 := Cash.L.packD _ _ (@Cash.Proof.hpos (Hy ℝ) q8 (⟨1, 0, 0⟩) rfl)
                      have q57 := @Cash.Proof.cLeaf (Hy ℝ) q8 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                      have q58 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat (Hy ℝ) q8 2) q57
                      have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q8 q5) q58 (@Cash.Proof.ajs _ _ _ _)
                      have q60 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q59 a
                      have q61 := @Cash.Proof.cLeaf (Hy ℝ) q8 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q62 := @Cash.Proof.cLeaf (Hy ℝ) q8 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q63 := Cash.Proof.both _ _ _ _ _ _ _ q61 q62 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q54) rfl
                      have q65 := Cash.Proof.mulL _ _ _ _ _ _ q22 q64 (@Cash.Proof.aj _ _ q53 _)
                      have q66 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos (Hy ℝ) q8 (⟨1, 0, 1⟩) rfl) q65 (Cash.L.negD _ _ 5 q63 (Cash.L.packD _ _ q60))
                      have q67 := @Cash.Proof.cLeaf (Hy ℝ) q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q68 := @Cash.Proof.cLeaf (Hy ℝ) q8 q54 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                      have q69 := Cash.Proof.both _ _ _ _ _ _ _ q67 q68 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL (Hy ℝ) q8 Cash.Proof.eps) rfl
                      have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q54) rfl
                      have q72 := Cash.Proof.mulL _ _ _ _ _ _ q70 q71 (@Cash.Proof.aj _ _ _ _)
                      have q73 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos (Hy ℝ) q8 (⟨2, 0, 0⟩) rfl) q72 (Cash.L.negD _ _ _ q69 q66)
                      let q74 : (Hy ℝ) := Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps
                      let q75 := Cash.Proof.leaf ⟨1, 0, 0⟩ q54
                      let q76 := Cash.Proof.node q74 q75
                      have q77 := @Cash.L.linkAtom (Hy ℝ) q8 Cash.L.HRules.hyperLaw q76
                      have q78 := @Cash.Proof.aLeaf (Hy ℝ) q8 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q79 := Cash.Proof.left0 _ _ _ _ _ q78 (@Cash.Proof.aj (Hy ℝ) q8 q74 q75)
                      let q80 := Cash.Proof.pre (Cash.L.Lg q76) 1 Cash.Proof.eps
                      let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ q80
                      have q82 := @Cash.Proof.cLeaf (Hy ℝ) q8 q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q83 := Cash.Proof.both _ _ _ _ _ _ _ q67 q82 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q85 := fun (q52 : Cash.L.D (Cash.Proof.node q53 q55) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q77 (@Cash.L.linkOne (Hy ℝ) q8 Cash.L.HRules.hyperLaw) q79 (@Cash.Proof.azr (Hy ℝ) q8 q81) 6 1 _ _
                        (Cash.L.negD _ _ _ q83 q52) q56 q73 (@Cash.L.topD (Hy ℝ) q8 q81) (@Eq.refl Bool true)
                      have q86 := Cash.Proof.preL q9 _ _ _ 1 (@Cash.Proof.epsL (Hy ℝ) q8 q10)
                      have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
                      have q88 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q8 q9) (@Cash.Proof.normAtom (Hy ℝ) q8 q4) q87
                      have q89 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne (Hy ℝ) q8) q67
                      have q90 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q8 q5) q89 (@Cash.Proof.ajs (Hy ℝ) q8 q75 q74)
                      have q91 := @Cash.Proof.cLeaf (Hy ℝ) q8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q92 := Cash.Proof.both _ _ _ _ _ _ _ q91 q62 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q93 := Cash.Proof.normSub _ _ _ _ _ q88 (Cash.Proof.normNeg _ _ _ q90 q92) (@Cash.Proof.right1 _ _ q53 q55 q50 _ _ (@Cash.Proof.aj _ _ q50 q55) (@Cash.Proof.aj _ _ q53 _))
                      have q94 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q93 (And.left (log_unit n))
                      have q95 := @Cash.Proof.cLeaf (Hy ℝ) q8 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q96 := Cash.Proof.both _ _ _ _ _ _ _ q95 q82 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q97 := Cash.Proof.both _ _ _ _ _ _ _ q67 q96 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q98 := @Cash.Proof.cLeaf (Hy ℝ) q8 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q99 := Cash.Proof.left0 _ _ _ _ _ q98 (@Cash.Proof.azl (Hy ℝ) q8 q75)
                      have q100 := Cash.Proof.left1 _ _ _ _ _ q99 (@Cash.Proof.aj (Hy ℝ) q8 q74 q75)
                      let q101 := Cash.Proof.pre (Cash.L.Lg q50) 1 Cash.Proof.eps
                      have q102 := @Cash.Proof.cLeaf (Hy ℝ) q8 q101 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q103 := Cash.Proof.left0 _ _ _ _ _ q102 (@Cash.Proof.azl (Hy ℝ) q8 q81)
                      have q104 := @Cash.Proof.cLeaf (Hy ℝ) q8 q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q105 := @Cash.Proof.cLeaf (Hy ℝ) q8 q80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q106 := Cash.Proof.leaf ⟨1, 0, 0⟩ q101
                      let q107 := Cash.Proof.leaf ⟨0, 1, 0⟩ q101
                      have q108 := @Cash.Proof.both (Hy ℝ) _ q106 (Cash.Proof.leaf ⟨0, 1, 0⟩ q80) q107 q81 Cash.Proof.z Cash.Proof.z Cash.Proof.z q104 q105 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      let q109 := Cash.Proof.node q106 (Cash.Proof.leaf ⟨0, 1, 0⟩ q80)
                      have q110 := Cash.L.negD _ _ _ q108 (@Cash.L.topD (Hy ℝ) q8 q109)
                      have q112 := fun (q48 : Cash.L.D q50 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q77 q51 q100 q103 1 _ 6 7 (Cash.L.negD _ _ _ q83 (Cash.L.refute _ _ q85)) q48 (Cash.L.negD _ _ 5 q97 (Cash.L.packD _ _ q94)) q110
                        (@Eq.refl Bool true)
                      have q113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q11) rfl
                      have q114 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q15) rfl
                      have q115 := Cash.Proof.mulL _ _ _ _ _ _ q113 q114 (@Cash.Proof.aj _ _ _ _)
                      have q116 := @Cash.Proof.cLeaf (Hy ℝ) q8 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q117 := @Cash.Proof.cLeaf (Hy ℝ) q8 q15 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q118 := Cash.Proof.both _ _ _ _ _ _ _ q116 q117 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      let q124 := Cash.Proof.pre q5 1 q14
                      let q125 := Cash.Proof.leaf ⟨0, 1, 1⟩ q54
                      let q126 := Cash.Proof.leaf ⟨0, 2, 0⟩ q14
                      have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q54) rfl
                      have q128 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL (Hy ℝ) q8 q14)
                      have q129 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) q128 rfl
                      have q130 := Cash.Proof.mulR _ _ _ _ _ _ q127 q129 (@Cash.Proof.ajs _ _ q125 _)
                      have q131 := Cash.Proof.mulL _ _ _ _ _ _ (@Cash.Proof.mulR _ _ q53 q126 q53 q53 q126 _ (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _ (@Cash.Proof.epsL (Hy ℝ) q8 Cash.Proof.eps) (@Eq.refl Bool true))
                        (@Cash.Proof.mLeaf _ _ _ q14 q14 _ _ _ (@Cash.Proof.epsL _ _ q14) (@Eq.refl Bool true)) (@Cash.Proof.aj _ _ q53 q126)) q130 (@Cash.Proof.both _ _ q53 q126 _ q125 _ _ _ (@Cash.Proof.aj _ _ q53 _)
                        (@Cash.Proof.ajs _ _ q126 q125) (@Cash.Proof.aj _ _ _ _))
                      let q133 : (Hy ℝ) := Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps
                      have q134 := @Cash.L.linkAtom (Hy ℝ) q8 Cash.L.HRules.hyperLaw q133
                      have q135 := Cash.Proof.left0 _ _ _ _ _ q61 (@Cash.Proof.azl (Hy ℝ) q8 q75)
                      have q137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Hy ℝ) q8 Cash.Proof.eps) rfl
                      have q138 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos (Hy ℝ) q8 (⟨2, 0, 0⟩) rfl) q137 q56
                      have q139 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q8 q5) (@Cash.Proof.normAtom (Hy ℝ) q8 (hlog q5))
                      let q140 := Cash.Proof.pre (Cash.L.Lg q133) 1 Cash.Proof.eps
                      have q141 := @Cash.Proof.cLeaf (Hy ℝ) q8 q140 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q142 := Cash.Proof.pre (hlog q5) 1 Cash.Proof.eps
                      let q143 := Cash.Proof.leaf ⟨1, 0, 0⟩ q142
                      have q144 := Cash.Proof.left0 _ _ _ _ _ q141 (@Cash.Proof.azl (Hy ℝ) q8 q143)
                      have q145 := @Cash.Proof.cLeaf (Hy ℝ) q8 q140 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q146 := @Cash.Proof.cLeaf (Hy ℝ) q8 q142 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q147 := Cash.Proof.both _ _ _ _ _ _ _ q145 q146 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      let q148 := Cash.Proof.leaf ⟨1, 0, 0⟩ q140
                      let q149 := Cash.Proof.leaf ⟨0, 1, 0⟩ q142
                      have q150 := @Cash.L.topD (Hy ℝ) q8 (Cash.Proof.node q148 q149)
                      have q152 := fun (q136 : Cash.L.D q75 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q139 q134 q135 q144 _ _ _ 7 q136 q138 q73 (Cash.L.negD _ _ _ q147 q150) (@Eq.refl Bool true)
                      have q153 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos (Hy ℝ) q8 (⟨2, 0, 0⟩) rfl) q137 (@Cash.L.topD (Hy ℝ) q8 q53)
                      let q155 := Cash.Proof.pre (Cash.L.Lg q45) 1 Cash.Proof.eps
                      let q156 := Cash.Proof.leaf ⟨1, 0, 0⟩ q155
                      let q157 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
                      let q158 := Cash.Proof.pre (Cash.L.Lg q157) 1 Cash.Proof.eps
                      let q159 := Cash.Proof.leaf ⟨0, 1, 0⟩ q158
                      let q160 := Cash.Proof.node (Cash.Proof.node q156 q159) q148
                      have q161 := @Cash.L.linkAtom (Hy ℝ) q8 Cash.L.HRules.hyperLaw q157
                      have q162 := @Cash.L.linkAtom (Hy ℝ) q8 Cash.L.HRules.hyperLaw q45
                      have q163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Hy ℝ) q8 Cash.Proof.eps) rfl
                      have q164 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne (Hy ℝ) q8 Cash.L.HRules.hyperLaw) q134 (@Cash.Proof.hpos (Hy ℝ) q8 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.hpos (Hy ℝ) q8 (⟨2, 0, 0⟩) rfl) q163 q141
                      let q165 := Cash.Proof.leaf ⟨1, 0, 0⟩ q158
                      let q166 := Cash.Proof.leaf ⟨0, 1, 0⟩ q140
                      have q167 := @Cash.Proof.cLeaf (Hy ℝ) q8 q158 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q168 := Cash.Proof.left1 _ _ _ _ _ q167 (@Cash.Proof.azr (Hy ℝ) q8 q156)
                      have q169 := @Cash.Proof.both (Hy ℝ) _ (Cash.Proof.node q156 q159) q148 q165 q166 q156 Cash.Proof.z q156 q168 q145 (@Cash.Proof.azr (Hy ℝ) q8 q156)
                      have q170 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q161 q164 q162 q25 (@Cash.Proof.aj (Hy ℝ) q8 q165 q166) q169
                      have q172 := @Cash.L.linkAtom (Hy ℝ) q8 Cash.L.HRules.hyperLaw q46
                      let q177 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 1 q24)
                      have q178 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q9 _ _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q8 q9) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl
                        (Hy ℝ) q8 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (Cash.NSARules.nat_nonneg (logUnit n))
                      have q179 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Hy ℝ) q8) (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q180 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q8 q2) q179 (@Cash.Proof.azr (Hy ℝ) q8 q157)
                      have q181 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q180 (Cash.NSARules.nat_nonneg rolls)
                      have q183 := fun (q176 : Cash.L.D q177 2) => Cash.L.Product.conflict _ _ _ q29 5 5 _ (Cash.L.packD _ _ q178) (Cash.L.packD _ _ q181) q176 rfl
                      let q185 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                      let q187 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 1 Cash.Proof.eps)
                      have q189 := fun (q186 : Cash.L.D q187 4) => Cash.L.Product.conflict _ _ _ q87 _ _ _ q186 (@Cash.L.topD (Hy ℝ) q8 q185) (Cash.L.refute _ _ q112) rfl
                      have q190 := Cash.L.intersect _ _ 5 (Cash.L.refute _ _ q189) (Cash.L.packD _ _ q178)
                      have q192 := fun (q184 : Cash.L.D q185 6) => Cash.L.Product.conflict _ _ _ q87 _ _ _ q190 q184 (Cash.L.refute _ _ q112) rfl
                      have q194 := fun (q175 : Cash.L.D q12 2) => Cash.L.Product.conflict _ _ _ q32 _ _ _ (Cash.L.refute _ _ q183) (Cash.L.refute _ _ q192) q175 rfl
                      let q196 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                      have q197 := And.right (And.right (@Cash.Rules.inv_rule (Hy ℝ) q8 q5))
                      have q199 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Hy ℝ) q8) (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q200 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q8 q13) q199 (@Cash.Proof.azr (Hy ℝ) q8 q196)
                      have q205 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q8 q5) q62
                      have q206 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Hy ℝ) q8) q205 (@Cash.Proof.azl (Hy ℝ) q8 q55)
                      have q209 := fun (q204 : q5 ≤ 0) => have q207 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q206 q204 :); have q208 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q207) (Cash.L.negD _ _ _ q62
                        (Cash.L.refute _ _ q152)) :); (Cash.L.botD _ q208 :)
                      have q210 := fun (q195 : Cash.L.D q196 6) => have q203 := (fun (q198 : 0 < q13) => have q201 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q200 q198 :); have q202 := (@Cash.L.packD
                        (Hy ℝ) _ q196 Cash.Proof.Kind.gt q201 :); (Cash.L.botD _ (Cash.L.intersect _ 1 _ q202 q195) :) :); (Or.elim (And.left q197) q203 q209 :)
                      have q212 := fun (q174 : Cash.L.D q46 2) => Cash.L.Product.conflict _ _ _ q35 _ _ _ (Cash.L.refute _ _ q194) (Cash.L.refute _ _ q210) q174 rfl
                      have q213 := @Cash.Proof.left0 (Hy ℝ) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q38) q45 q46 Cash.Proof.z q45 q43 (@Cash.Proof.azl (Hy ℝ) q8 q45)
                      let q214 := Cash.Proof.pre (Cash.L.Lg q46) 1 Cash.Proof.eps
                      have q215 := @Cash.Proof.cLeaf (Hy ℝ) q8 q214 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q216 := Cash.Proof.left1 _ _ _ _ _ q215 (@Cash.Proof.azr (Hy ℝ) q8 q156)
                      have q217 := @Cash.Proof.cLeaf (Hy ℝ) q8 q24 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                      have q218 := Cash.Proof.both _ _ _ _ _ _ _ q39 q217 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      let q220 := Cash.Proof.leaf ⟨0, 1, 0⟩ q214
                      let q221 := Cash.Proof.node q156 q220
                      have q228 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q140) rfl
                      have q229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q155) (@Eq.refl Bool true)
                      have q230 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q158) rfl
                      let q231 := Cash.Proof.leaf ⟨0, 1, 0⟩ q155
                      have q232 := Cash.Proof.mulL _ _ _ _ _ _ q229 q230 (@Cash.Proof.aj (Hy ℝ) q8 q231 q165)
                      have q233 := @Cash.Proof.aj (Hy ℝ) q8 (Cash.Proof.node q231 q165) q166
                      have q235 := @Cash.Proof.cLeaf (Hy ℝ) q8 q142 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q236 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q8 (hlog q5)) q235
                      let q237 := Cash.Proof.pre (hlog q5⁻¹) 1 Cash.Proof.eps
                      have q238 := @Cash.Proof.cLeaf (Hy ℝ) q8 q237 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q239 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q8 (hlog q5⁻¹)) q238
                      let q240 := Cash.Proof.leaf ⟨0, 1, 0⟩ q237
                      have q241 := Cash.Proof.normSub _ _ _ _ _ q236 q239 (@Cash.Proof.ajs (Hy ℝ) q8 q149 q240)
                      have q242 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q241 (And.right (And.right (Cash.L.HRules.inv q5)))
                      have q243 := @Cash.Proof.cLeaf (Hy ℝ) q8 q237 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q244 := Cash.Proof.both _ _ _ _ _ _ _ q243 q146 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      let q245 := Cash.Proof.leaf ⟨1, 0, 0⟩ q237
                      have q246 := @Cash.L.unpackD (Hy ℝ) q8 (Cash.Proof.node q245 q143) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q244 (Cash.L.packD _ _ q242))
                      let q249 := Cash.Proof.pre (Cash.L.Lg q185) 1 Cash.Proof.eps
                      let q250 := Cash.Proof.leaf ⟨0, 1, 0⟩ q249
                      let q251 := Cash.Proof.pre (Cash.L.Lg q187) 1 Cash.Proof.eps
                      let q252 := Cash.Proof.leaf ⟨0, 1, 0⟩ q251
                      let q253 := Cash.Proof.node (Cash.Proof.node q106 q250) q252
                      have q254 := @Cash.L.linkAtom (Hy ℝ) q8 Cash.L.HRules.hyperLaw q187
                      have q255 := @Cash.L.linkAtom (Hy ℝ) q8 Cash.L.HRules.hyperLaw q185
                      let q256 := Cash.Proof.leaf ⟨1, 0, 0⟩ q251
                      let q257 := Cash.Proof.leaf ⟨1, 0, 0⟩ q249
                      have q258 := @Cash.Proof.cLeaf (Hy ℝ) q8 q249 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q259 := Cash.Proof.left1 _ _ _ _ _ q258 (@Cash.Proof.azr (Hy ℝ) q8 q106)
                      have q260 := @Cash.Proof.cLeaf (Hy ℝ) q8 q251 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q261 := @Cash.Proof.both (Hy ℝ) _ (Cash.Proof.node q106 q250) q252 q257 q256 q106 Cash.Proof.z q106 q259 q260 (@Cash.Proof.azr (Hy ℝ) q8 q106)
                      have q262 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q254 q255 q51 q87 (@Cash.Proof.ajs (Hy ℝ) q8 q256 q257) q261
                      have q263 := @Cash.L.weaken (Hy ℝ) _ q50 1 3 rfl (Cash.L.refute _ _ q112)
                      have q264 := fun (q248 : Cash.L.D q253 3) => Cash.L.orClash _ _ _ _ q262 q263 q248
                      have q265 := @Cash.L.unpackD (Hy ℝ) q8 q253 Cash.Proof.Kind.eq (Cash.L.refute _ _ q264)
                      have q266 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q251) rfl
                      have q267 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q101) (@Eq.refl Bool true)
                      have q268 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q249) rfl
                      have q269 := @Cash.Proof.mulL (Hy ℝ) _ q106 q250 q74 q107 q257 (Cash.Proof.node q107 q257) q267 q268 (@Cash.Proof.aj (Hy ℝ) q8 q107 q257)
                      have q270 := @Cash.Proof.aj (Hy ℝ) q8 (Cash.Proof.node q107 q257) q256
                      have q271 := Cash.Proof.heqMul _ _ _ q265 (Cash.Proof.mulL _ _ _ _ _ _ q269 q266 q270)
                      let q273 := Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps
                      let q274 := Cash.Proof.leaf ⟨1, 0, 0⟩ q273
                      let q275 := Cash.Proof.node (Cash.Proof.node q245 q220) q274
                      have q276 := @Cash.L.linkAtom (Hy ℝ) q8 Cash.L.HRules.hyperLaw q12
                      have q277 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q8 q5) (@Cash.Proof.normAtom (Hy ℝ) q8 q5) (@Cash.Proof.normAtom (Hy ℝ) q8 q13)
                      have q278 := Cash.L.linkGiven _ _ _ q277 (@Cash.Proof.normAtom (Hy ℝ) q8 (hlog q5⁻¹))
                      have q279 := @Cash.Proof.cLeaf (Hy ℝ) q8 q273 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q280 := Cash.Proof.leaf ⟨1, 0, 0⟩ q214
                      have q281 := Cash.Proof.left0 _ _ _ _ _ q243 (@Cash.Proof.azl (Hy ℝ) q8 q280)
                      have q282 := Cash.Proof.both _ _ _ _ _ _ _ q281 q279 (@Cash.Proof.azr (Hy ℝ) q8 q280)
                      have q283 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q276 q278 q172 q35 (@Cash.Proof.ajs (Hy ℝ) q8 q274 q245) q282
                      have q297 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q273) rfl
                      have q298 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q237) rfl
                      have q299 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q214) (@Eq.refl Bool true)
                      have q300 := @Cash.Proof.mulL (Hy ℝ) _ q245 q220 q74 q240 q280 (Cash.Proof.node q240 q280) q298 q299 (@Cash.Proof.aj (Hy ℝ) q8 q240 q280)
                      let q301 := Cash.Proof.leaf ⟨0, 1, 0⟩ q273
                      have q302 := @Cash.Proof.aj (Hy ℝ) q8 (Cash.Proof.node q240 q280) q301
                      let q305 := Cash.Proof.pre (Cash.L.Lg q177) 1 Cash.Proof.eps
                      let q306 := Cash.Proof.leaf ⟨1, 0, 0⟩ q305
                      let q307 := Cash.Proof.node q257 (Cash.Proof.node q306 q301)
                      have q308 := @Cash.L.linkAtom (Hy ℝ) q8 Cash.L.HRules.hyperLaw q177
                      have q309 := @Cash.Proof.cLeaf (Hy ℝ) q8 q305 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q310 := Cash.Proof.leaf ⟨0, 1, 0⟩ q305
                      have q311 := @Cash.Proof.left0 (Hy ℝ) _ q310 q274 q306 Cash.Proof.z q274 q309 (@Cash.Proof.azl (Hy ℝ) q8 q274)
                      have q312 := Cash.Proof.both _ _ _ _ _ _ _ q258 q311 (@Cash.Proof.azl (Hy ℝ) q8 q274)
                      have q313 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q308 q255 q276 q32 (@Cash.Proof.ajs (Hy ℝ) q8 q306 q257) q312
                      have q315 := @Cash.Proof.cLeaf (Hy ℝ) q8 q249 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q316 := @Cash.Proof.cLeaf (Hy ℝ) q8 q305 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q317 := Cash.Proof.both _ _ _ _ _ _ _ q316 q279 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q318 := @Cash.Proof.both (Hy ℝ) _ q257 (Cash.Proof.node q306 q301) q250 (Cash.Proof.node q310 q274) Cash.Proof.z Cash.Proof.z Cash.Proof.z q315 q317 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q322 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q249) rfl
                      have q323 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q305) rfl
                      have q324 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q273) rfl
                      have q325 := Cash.Proof.mulL _ _ _ _ _ _ q323 q324 (@Cash.Proof.aj (Hy ℝ) q8 q310 q274)
                      have q326 := @Cash.Proof.aj (Hy ℝ) q8 q250 (Cash.Proof.node q310 q274)
                      have q329 := Cash.Proof.right1 _ _ _ _ _ q315 (@Cash.Proof.azr (Hy ℝ) q8 q280)
                      let q330 := Cash.Proof.node q107 q280
                      have q331 := @Cash.Proof.left1 (Hy ℝ) _ q107 q257 (Cash.Proof.node q280 q250) q280 q330 q329 (@Cash.Proof.aj (Hy ℝ) q8 q107 q280)
                      have q332 := Cash.Proof.right1 _ _ _ _ _ q331 (@Cash.Proof.aj (Hy ℝ) q8 q240 q330)
                      let q333 := Cash.Proof.node q310 q256
                      have q334 := @Cash.Proof.aj (Hy ℝ) q8 (Cash.Proof.node q240 q330) q333
                      have q335 := Cash.Proof.both _ _ _ _ _ _ _ q332 (@Cash.Proof.ajs (Hy ℝ) q8 q256 q310) q334
                      have q337 := @Cash.Proof.left1 (Hy ℝ) _ q165 q245 q240 Cash.Proof.z q165 q238 (@Cash.Proof.azr (Hy ℝ) q8 q165)
                      let q338 := Cash.Proof.node q165 q330
                      have q339 := @Cash.Proof.right0 (Hy ℝ) _ q240 q330 (Cash.Proof.node q165 q245) q165 q338 q337 (@Cash.Proof.aj (Hy ℝ) q8 q165 q330)
                      have q340 := Cash.Proof.left1 _ _ _ _ _ q339 (@Cash.Proof.aj (Hy ℝ) q8 q231 q338)
                      let q341 := Cash.Proof.node q166 q256
                      have q342 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Hy ℝ) q8 q166 q256) (@Cash.Proof.aj (Hy ℝ) q8 q310 q341)
                      let q343 := Cash.Proof.node q310 q341
                      have q344 := Cash.Proof.left0 _ _ _ _ _ q342 (@Cash.Proof.aj (Hy ℝ) q8 q343 q143)
                      have q345 := @Cash.Proof.aj (Hy ℝ) q8 (Cash.Proof.node q231 q338) (Cash.Proof.node q343 q143)
                      let q348 := Cash.Proof.node q165 q333
                      have q349 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q254 q161 q308 q29 (@Cash.Proof.ajs (Hy ℝ) q8 q256 q165) (@Cash.Proof.both _ _ q159 _ q165 q256 _ q306 q306 q167 (@Cash.Proof.left1 _ _ q306 q252 q256 _ q306 q260
                        (@Cash.Proof.azr _ _ q306)) (@Cash.Proof.azl _ _ q306))
                      have q351 := @Cash.Proof.cLeaf (Hy ℝ) q8 q158 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q352 := @Cash.Proof.cLeaf (Hy ℝ) q8 q251 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q353 := Cash.Proof.both _ _ _ _ _ _ _ q309 q352 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q354 := @Cash.Proof.both (Hy ℝ) _ q165 q333 q159 (Cash.Proof.node q306 q252) Cash.Proof.z Cash.Proof.z Cash.Proof.z q351 q353 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q358 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q158) rfl
                      have q359 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q305) rfl
                      have q360 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q251) rfl
                      have q361 := Cash.Proof.mulL _ _ _ _ _ _ q359 q360 (@Cash.Proof.aj (Hy ℝ) q8 q306 q252)
                      have q362 := @Cash.Proof.aj (Hy ℝ) q8 q159 (Cash.Proof.node q306 q252)
                      have q366 := fun (q364 : Cash.L.D q109 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q77 q51 q100 q103 1 _ 6 1 (Cash.L.negD _ _ _ q83 (Cash.L.refute _ _ q85)) (@Cash.L.topD (Hy ℝ) q8 q50) (Cash.L.negD _ _ 5 q97
                        (Cash.L.packD _ _ q94)) (@Cash.L.negD _ _ q109 _ 2 q108 q364) rfl
                      have q367 := @Cash.L.unpackD (Hy ℝ) q8 q109 Cash.Proof.Kind.ge (Cash.L.refute _ _ q366)
                      have q369 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos (Hy ℝ) q8 (⟨1, 0, 1⟩) rfl) q25 (@Cash.L.topD (Hy ℝ) q8 q157)
                      have q376 := fun (q374 : Cash.L.D q81 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q77 (@Cash.L.linkOne (Hy ℝ) q8 Cash.L.HRules.hyperLaw) q79 (@Cash.Proof.azr (Hy ℝ) q8 q81) 7 1 _ _ (@Cash.L.negD _ _ _ q76 7 q83
                        (@Cash.L.topD _ _ _)) q56 q73 q374 rfl
                      have q377 := @Cash.L.unpackD (Hy ℝ) q8 q81 Cash.Proof.Kind.ge (Cash.L.refute _ _ q376)
                      have q380 := @Cash.Proof.cLeaf (Hy ℝ) q8 q155 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q381 := @Cash.Proof.cLeaf (Hy ℝ) q8 q214 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q382 := @Cash.Proof.both (Hy ℝ) _ q107 q280 q106 q220 Cash.Proof.z Cash.Proof.z Cash.Proof.z q102 q381 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q383 := @Cash.Proof.both (Hy ℝ) _ q165 q330 q159 (Cash.Proof.node q106 q220) Cash.Proof.z Cash.Proof.z Cash.Proof.z q351 q382 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q384 := Cash.Proof.both _ _ _ _ _ _ _ q380 q383 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q385 := @Cash.Proof.left1 (Hy ℝ) _ q166 q256 q252 Cash.Proof.z q166 q352 (@Cash.Proof.azr (Hy ℝ) q8 q166)
                      have q386 := @Cash.Proof.both (Hy ℝ) _ q310 q341 q306 q252 Cash.Proof.z q166 q166 q309 q385 (@Cash.Proof.azl (Hy ℝ) q8 q166)
                      have q387 := @Cash.Proof.left0 (Hy ℝ) _ q343 q143 (Cash.Proof.node q306 q252) q166 (Cash.Proof.node q166 q143) q386 (@Cash.Proof.aj (Hy ℝ) q8 q166 q143)
                      have q388 := Cash.Proof.both _ _ _ _ _ _ _ q384 q387 (@Cash.Proof.azl _ _ _)
                      have q390 := Cash.Proof.both _ _ _ _ _ _ _ q141 q235 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q396 := @Cash.Proof.cLeaf (Hy ℝ) q8 Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                      have q397 := @Cash.Proof.left0 (Hy ℝ) _ (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q196 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) Cash.Proof.z q196 q396 (@Cash.Proof.azl (Hy ℝ) q8 q196)
                      have q398 := Cash.Proof.left1 _ _ _ _ _ q145 (@Cash.Proof.azr (Hy ℝ) q8 q245)
                      have q399 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL (Hy ℝ) q8 Cash.Proof.eps) rfl
                      have q400 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos (Hy ℝ) q8 (⟨1, 0, 1⟩) rfl) q399 q56
                      have q401 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL (Hy ℝ) q8 Cash.Proof.eps) rfl
                      have q402 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q14) rfl
                      have q403 := @Cash.Proof.aj (Hy ℝ) q8 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q196
                      have q404 := @Cash.Proof.cLeaf (Hy ℝ) q8 q14 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q405 := Cash.Proof.both _ _ _ _ _ _ _ q67 q404 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q407 := Cash.Proof.both _ _ _ _ _ _ _ q243 q141 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      let q408 := Cash.Proof.node q165 q240
                      have q409 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (Hy ℝ) q8 q165 q240) (@Cash.Proof.aj (Hy ℝ) q8 q408 q330)
                      let q410 := Cash.Proof.node q408 q330
                      have q411 := Cash.Proof.left1 _ _ _ _ _ q409 (@Cash.Proof.aj (Hy ℝ) q8 q231 q410)
                      have q412 := @Cash.Proof.aj (Hy ℝ) q8 (Cash.Proof.node q231 q410) q343
                      have q414 := @Cash.Proof.left0 (Hy ℝ) _ q165 q240 q159 Cash.Proof.z q240 q351 (@Cash.Proof.azl (Hy ℝ) q8 q240)
                      have q415 := @Cash.Proof.both (Hy ℝ) _ q408 q330 q159 (Cash.Proof.node q106 q220) q240 Cash.Proof.z q240 q414 q382 (@Cash.Proof.azr (Hy ℝ) q8 q240)
                      have q416 := Cash.Proof.both _ _ _ _ _ _ _ q380 q415 (@Cash.Proof.azl (Hy ℝ) q8 q240)
                      have q417 := Cash.Proof.both _ _ _ _ _ _ _ q416 q386 (@Cash.Proof.aj (Hy ℝ) q8 q240 q166)
                      have q424 := @Cash.Proof.cLeaf (Hy ℝ) q8 q124 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q425 := Cash.Proof.both _ _ _ _ _ _ _ q67 q424 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q426 := Cash.Proof.both _ _ _ _ _ _ _ q68 q404 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q427 := Cash.Proof.both _ _ _ _ _ _ _ q425 q426 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      let q428 := Cash.Proof.leaf ⟨0, 1, 0⟩ q124
                      have q430 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q124) rfl
                      have q431 := Cash.Proof.mulL _ _ _ _ _ _ q70 q430 (@Cash.Proof.aj _ _ _ _)
                      have q432 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q14) rfl
                      have q433 := Cash.Proof.mulL _ _ _ _ _ _ q71 q432 (@Cash.Proof.aj _ _ q75 _)
                      let q434 := Cash.Proof.leaf ⟨0, 2, 0⟩ q124
                      let q435 := Cash.Proof.leaf ⟨4, 0, 0⟩ q14
                      have q436 := @Cash.Proof.aj (Hy ℝ) q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q434) (Cash.Proof.node q75 q435)
                      let q439 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
                      let q440 := Cash.Proof.node q53 q439
                      let q441 := Cash.Proof.pre q2 1 q54
                      let q442 := Cash.Proof.leaf ⟨1, 0, 1⟩ q441
                      let q443 := Cash.Proof.node q442 q125
                      let q444 := Cash.Proof.node q440 q443
                      have q445 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Hy ℝ) q8 Cash.Proof.eps) rfl
                      have q446 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q24) rfl
                      have q447 := Cash.Proof.mulL _ _ _ _ _ _ q445 q446 (@Cash.Proof.aj (Hy ℝ) q8 q53 q439)
                      have q448 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL (Hy ℝ) q8 q54) rfl
                      have q449 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL (Hy ℝ) q8 q54)
                      have q450 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) q449 rfl
                      have q451 := Cash.Proof.mulL _ _ _ _ _ _ q448 q450 (@Cash.Proof.ajs (Hy ℝ) q8 q125 q442)
                      have q452 := @Cash.Proof.mulR (Hy ℝ) _ q53 q125 q440 q440 q443 q444 q447 q451 (@Cash.Proof.aj (Hy ℝ) q8 q440 q443)
                      have q455 := @Cash.Proof.cLeaf (Hy ℝ) q8 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q456 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q8 q2) q455
                      have q457 := @Cash.Proof.normSub (Hy ℝ) _ 0 q2 Cash.Proof.z q439 q439 (@Cash.Proof.normZero (Hy ℝ) q8) q456 (@Cash.Proof.azl (Hy ℝ) q8 q439)
                      have q469 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q24) rfl
                      have q470 := Cash.Proof.mulL _ _ _ _ _ _ q137 q469 (@Cash.Proof.aj _ _ q133 _)
                      have q471 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q441) rfl
                      have q472 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q54) rfl
                      have q473 := Cash.Proof.mulL _ _ _ _ _ _ q471 q472 (@Cash.Proof.aj _ _ _ q55)
                      let q474 := Cash.Proof.leaf ⟨0, 2, 0⟩ q24
                      let q475 := Cash.Proof.leaf ⟨1, 0, 0⟩ q441
                      have q476 := @Cash.Proof.aj (Hy ℝ) q8 (Cash.Proof.node q133 q474) (Cash.Proof.node q475 q55)
                      let q478 := Cash.Proof.node q474 q434
                      have q479 := Cash.Proof.both _ _ _ _ _ _ _ q61 (@Cash.Proof.ajs (Hy ℝ) q8 q434 q474) (@Cash.Proof.azl (Hy ℝ) q8 q478)
                      have q480 := @Cash.Proof.left0 (Hy ℝ) _ q75 q435 q55 Cash.Proof.z q435 q62 (@Cash.Proof.azl (Hy ℝ) q8 q435)
                      have q481 := @Cash.Proof.right1 (Hy ℝ) _ q475 q55 (Cash.Proof.node q75 q435) q435 (Cash.Proof.node q475 q435) q480 (@Cash.Proof.aj (Hy ℝ) q8 q475 q435)
                      have q482 := @Cash.Proof.aj (Hy ℝ) q8 q478 (Cash.Proof.node q475 q435)
                      let q485 := Cash.Proof.pre q9 1 q37
                      let q486 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q485) q428) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q49) (Cash.Proof.leaf ⟨1, 0, 1⟩ q54))
                      have q487 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL (Hy ℝ) q8 q14)
                      have q488 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (Cash.Proof.preL q9 _ _ _ 1 q487) rfl
                      have q489 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) q128 rfl
                      have q490 := Cash.Proof.mulL _ _ _ _ _ _ q488 q489 (@Cash.Proof.aj _ _ _ _)
                      have q491 := Cash.Proof.mulR _ _ _ _ _ _ (@Cash.Proof.mulL _ _ q50 q55 q53 q50 q55 _ (@Cash.Proof.mLeaf _ _ q49 _ q49 _ _ _ (@Cash.Proof.epsR _ _ q49) (@Eq.refl Bool true)) (@Cash.Proof.mLeaf _ _ q54 _ q54 _ _ _
                        (@Cash.Proof.epsR (Hy ℝ) q8 q54) (@Eq.refl Bool true)) (@Cash.Proof.aj _ _ q50 q55)) q490 (@Cash.Proof.ajs _ _ _ _)
                      let q493 := Cash.Proof.node q50 q55
                      have q494 := Cash.Proof.left1 _ _ _ _ _ q82 (@Cash.Proof.azr (Hy ℝ) q8 q50)
                      have q495 := Cash.Proof.left1 _ _ _ _ _ q146 (@Cash.Proof.azr (Hy ℝ) q8 q106)
                      have q496 := Cash.Proof.both _ _ _ _ _ _ _ q102 q235 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q497 := @Cash.Proof.hpos (Hy ℝ) q8 (⟨100000000, 0, 69314718⟩) rfl
                      have q498 := @Cash.Proof.azr (Hy ℝ) q8 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                      have q499 := @Cash.L.log2Upper (Hy ℝ) _ _ q148 (Cash.Proof.node (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps) q166) q134 (Cash.Proof.left1 _ _ _ _ _ q141 q498)
                      have q500 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Hy ℝ) q8 Cash.Proof.eps) rfl
                      have q501 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q140) rfl
                      have q502 := Cash.Proof.mulL _ _ _ _ _ _ q500 q501 (@Cash.Proof.aj _ _ q53 _)
                      have q503 := Cash.L.posScaleD _ _ _ 1 q497 q502 (Cash.L.packD _ _ q499)
                      have q504 := @Cash.L.unpackD (Hy ℝ) q8 (Cash.Proof.node q53 (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ q140)) Cash.Proof.Kind.gt q503
                      have q505 := @Cash.Proof.hpos (Hy ℝ) q8 (⟨2402265100367121, 0, 49999999⟩) rfl
                      have q506 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨2402265100367121, 0, 49999999⟩) (@Cash.Proof.epsL (Hy ℝ) q8 Cash.Proof.eps) rfl
                      have q507 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨0, 69314718, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q140) rfl
                      have q508 := Cash.Proof.mulL _ _ _ _ _ _ q506 q507 (@Cash.Proof.aj _ _ _ _)
                      have q509 := @Cash.Proof.aLeaf (Hy ℝ) q8 q140 (⟨0, 69314718, 0⟩) (⟨0, 1, 0⟩) (⟨0, 69314719, 0⟩) rfl
                      let q510 := Cash.Proof.leaf ⟨0, 69314719, 0⟩ q140
                      have q511 := Cash.Proof.right0 _ _ _ _ _ q509 (@Cash.Proof.aj (Hy ℝ) q8 q510 q256)
                      let q512 := Cash.Proof.node q510 q256
                      have q513 := Cash.Proof.right1 _ _ _ _ _ q511 (@Cash.Proof.aj (Hy ℝ) q8 q310 q512)
                      let q514 := Cash.Proof.node q310 q512
                      have q515 := Cash.Proof.right0 _ _ _ _ _ q513 (@Cash.Proof.aj (Hy ℝ) q8 q514 q143)
                      have q516 := @Cash.Proof.aj (Hy ℝ) q8 (Cash.Proof.leaf ⟨2402265100367121, 0, 49999999⟩ Cash.Proof.eps) q231
                      let q517 := Cash.Proof.node (Cash.Proof.leaf ⟨2402265100367121, 0, 49999999⟩ Cash.Proof.eps) q231
                      have q518 := Cash.Proof.right0 _ _ _ _ _ q516 (@Cash.Proof.aj (Hy ℝ) q8 q517 q338)
                      have q519 := @Cash.Proof.aj (Hy ℝ) q8 (Cash.Proof.node q517 q338) (Cash.Proof.node q514 q143)
                      have q521 := @Cash.Proof.hpos (Hy ℝ) q8 (⟨50000000, 0, 34657358⟩) rfl
                      have q522 := @Cash.Proof.cLeaf (Hy ℝ) q8 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                      have q523 := Cash.Proof.both _ _ _ _ _ _ _ q522 q145 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q524 := @Cash.Proof.left0 (Hy ℝ) _ (Cash.Proof.leaf ⟨0, 34657359, 49999999⟩ Cash.Proof.eps) q148 (Cash.Proof.leaf ⟨34657359, 0, 49999999⟩ Cash.Proof.eps) Cash.Proof.z q148 q522 (@Cash.Proof.azl (Hy ℝ) q8 q148)
                      have q525 := @Cash.L.log2Lower (Hy ℝ) _ _ q148 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 34657359, 49999999⟩ Cash.Proof.eps) q148) q134 q524
                      have q526 := @Cash.L.negD (Hy ℝ) _ (Cash.Proof.node (Cash.Proof.leaf ⟨0, 34657359, 49999999⟩ Cash.Proof.eps) q148) (Cash.Proof.node (Cash.Proof.leaf ⟨34657359, 0, 49999999⟩ Cash.Proof.eps) q166) 1 q523
                        (Cash.L.packD _ _ q525)
                      have q527 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Hy ℝ) q8 Cash.Proof.eps) rfl
                      have q528 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q140) rfl
                      have q529 := Cash.Proof.mulL _ _ _ _ _ _ q527 q528 (@Cash.Proof.aj _ _ q53 _)
                      have q530 := @Cash.Proof.cLeaf (Hy ℝ) q8 q140 (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                      have q531 := Cash.Proof.both _ _ _ _ _ _ _ q67 q530 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q532 := Cash.L.negD _ _ _ q531 (Cash.L.posScaleD _ _ _ 2 q521 q529 q526)
                      have q533 := @Cash.L.unpackD (Hy ℝ) q8 (Cash.Proof.node q74 (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ q140)) Cash.Proof.Kind.gt q532
                      have q534 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨0, 2402265100367121, 49999999⟩) (@Cash.Proof.epsL (Hy ℝ) q8 Cash.Proof.eps) rfl
                      have q535 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨69314719, 0, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q140) rfl
                      have q536 := Cash.Proof.mulL _ _ _ _ _ _ q534 q535 (@Cash.Proof.aj _ _ _ _)
                      have q539 := @Cash.Proof.cLeaf (Hy ℝ) q8 Cash.Proof.eps (⟨2402265100367121, 0, 49999999⟩) (⟨0, 2402265100367121, 49999999⟩) rfl
                      have q540 := Cash.Proof.both _ _ _ _ _ _ _ q539 q380 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q541 := @Cash.Proof.left1 (Hy ℝ) _ q107 q280 q220 Cash.Proof.z q107 q381 (@Cash.Proof.azr (Hy ℝ) q8 q107)
                      have q542 := @Cash.Proof.both (Hy ℝ) _ q165 q330 q159 q220 Cash.Proof.z q107 q107 q351 q541 (@Cash.Proof.azl (Hy ℝ) q8 q107)
                      have q543 := @Cash.Proof.both (Hy ℝ) _ q517 q338 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2402265100367121, 49999999⟩ Cash.Proof.eps) q156) (Cash.Proof.node q159 q220) Cash.Proof.z q107 q107 q540 q542 (@Cash.Proof.azl
                        (Hy ℝ) q8 q107)
                      have q544 := @Cash.Proof.cLeaf (Hy ℝ) q8 q140 (⟨0, 69314719, 0⟩) (⟨69314719, 0, 0⟩) rfl
                      have q545 := Cash.Proof.both _ _ _ _ _ _ _ q544 q352 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q546 := Cash.Proof.both _ _ _ _ _ _ _ q309 q545 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q547 := Cash.Proof.left0 _ _ _ _ _ q546 (@Cash.Proof.azl (Hy ℝ) q8 q143)
                      have q548 := Cash.Proof.both _ _ _ _ _ _ _ q543 q547 (@Cash.Proof.aj (Hy ℝ) q8 q107 q143)
                      have q553 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q485) rfl
                      have q554 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q124) rfl
                      have q555 := Cash.Proof.mulL _ _ _ _ _ _ q553 q554 (@Cash.Proof.aj _ _ _ _)
                      have q556 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q49) rfl
                      have q557 := Cash.Proof.mulL _ _ _ _ _ _ q556 q472 (@Cash.Proof.aj (Hy ℝ) q8 q50 q55)
                      let q558 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q485) (Cash.Proof.leaf ⟨2, 0, 0⟩ q124)
                      have q559 := Cash.Proof.mulL _ _ _ _ _ _ q555 q557 (@Cash.Proof.aj (Hy ℝ) q8 q558 q493)
                      have q560 := @Cash.Proof.cLeaf (Hy ℝ) q8 q485 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q561 := @Cash.Proof.cLeaf (Hy ℝ) q8 q124 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q562 := Cash.Proof.both _ _ _ _ _ _ _ q560 q561 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q563 := @Cash.Proof.cLeaf (Hy ℝ) q8 q49 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                      have q564 := @Cash.Proof.cLeaf (Hy ℝ) q8 q54 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                      have q565 := Cash.Proof.both _ _ _ _ _ _ _ q563 q564 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q566 := Cash.Proof.both _ _ _ _ _ _ _ q562 q565 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q571 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q485) rfl
                      have q572 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q124) rfl
                      have q573 := Cash.Proof.mulL _ _ _ _ _ _ q571 q572 (@Cash.Proof.aj _ _ _ _)
                      have q574 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q49) rfl
                      have q575 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q54) rfl
                      have q576 := Cash.Proof.mulL _ _ _ _ _ _ q574 q575 (@Cash.Proof.aj _ _ _ _)
                      let q577 := Cash.Proof.leaf ⟨4, 0, 0⟩ q485
                      let q578 := Cash.Proof.leaf ⟨0, 2, 0⟩ q49
                      let q579 := Cash.Proof.leaf ⟨2, 0, 0⟩ q54
                      let q580 := Cash.Proof.node q578 q579
                      have q581 := @Cash.Proof.aj (Hy ℝ) q8 (Cash.Proof.node q577 (Cash.Proof.leaf ⟨0, 4, 0⟩ q124)) q580
                      have q583 := @Cash.Proof.aLeaf (Hy ℝ) q8 q124 (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) (⟨0, 6, 0⟩) rfl
                      let q584 := Cash.Proof.leaf ⟨0, 6, 0⟩ q124
                      have q585 := Cash.Proof.left1 _ _ _ _ _ q583 (@Cash.Proof.aj (Hy ℝ) q8 q474 q584)
                      let q586 := Cash.Proof.node q474 q584
                      have q587 := Cash.Proof.right1 _ _ _ _ _ q585 (@Cash.Proof.aj (Hy ℝ) q8 q577 q586)
                      let q588 := Cash.Proof.node q579 q435
                      have q589 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Hy ℝ) q8 q435 q579) (@Cash.Proof.aj (Hy ℝ) q8 q578 q588)
                      let q590 := Cash.Proof.node q578 q588
                      have q591 := Cash.Proof.left1 _ _ _ _ _ q589 (@Cash.Proof.aj (Hy ℝ) q8 q475 q590)
                      have q592 := @Cash.Proof.aj (Hy ℝ) q8 (Cash.Proof.node q577 q586) (Cash.Proof.node q475 q590)
                      have q594 := @Cash.Proof.cLeaf (Hy ℝ) q8 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q595 := Cash.Proof.both _ _ _ _ _ _ _ q67 q594 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q596 := @Cash.Proof.cLeaf (Hy ℝ) q8 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q597 := @Cash.Proof.cLeaf (Hy ℝ) q8 q441 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q598 := Cash.Proof.both _ _ _ _ _ _ _ q596 q597 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q599 := Cash.Proof.both _ _ _ _ _ _ _ q598 q96 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q600 := Cash.Proof.both _ _ _ _ _ _ _ q595 q599 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      let q602 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                      let q603 := Cash.Proof.node q602 q475
                      have q604 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Hy ℝ) q8 q49) rfl
                      have q605 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Hy ℝ) q8 q54) rfl
                      have q606 := Cash.Proof.mulR _ _ _ _ _ _ q604 q605 (@Cash.Proof.aj (Hy ℝ) q8 q50 q55)
                      have q607 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preR _ _ q9 q24 q10 _ 1 (@Cash.Proof.preL _ _ q2 _ q10 q10 1 (@Cash.Proof.epsL (Hy ℝ) q8 q10))) rfl
                      have q608 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q449 rfl
                      have q609 := Cash.Proof.mulR _ _ _ _ _ _ q607 q608 (@Cash.Proof.aj (Hy ℝ) q8 q602 q475)
                      have q610 := Cash.Proof.mulL _ _ _ _ _ _ q606 q609 (@Cash.Proof.ajs (Hy ℝ) q8 q493 q603)
                      have q611 := Cash.Proof.mulR _ _ _ _ _ _ q447 q610 (@Cash.Proof.aj _ _ q440 _)
                      let q614 := Cash.Proof.leaf ⟨0, 1, 0⟩ q441
                      let q615 := Cash.Proof.node q12 q614
                      have q617 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q24) rfl
                      have q618 := Cash.Proof.mulL _ _ _ _ _ _ q70 q617 (@Cash.Proof.aj _ _ _ _)
                      have q619 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q11) rfl
                      have q620 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q441) rfl
                      have q621 := Cash.Proof.mulL _ _ _ _ _ _ q619 q620 (@Cash.Proof.aj _ _ _ _)
                      have q622 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q49) rfl
                      have q623 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q54) rfl
                      have q624 := Cash.Proof.mulL _ _ _ _ _ _ q622 q623 (@Cash.Proof.aj (Hy ℝ) q8 q578 q579)
                      let q625 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 2, 0⟩ q441)
                      have q626 := Cash.Proof.mulL _ _ _ _ _ _ q621 q624 (@Cash.Proof.aj (Hy ℝ) q8 q625 q580)
                      let q627 := Cash.Proof.leaf ⟨2, 0, 0⟩ q24
                      have q628 := @Cash.Proof.aj (Hy ℝ) q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q627) (Cash.Proof.node q625 q580)
                      let q631 := Cash.Proof.pre q9 1 (Cash.Proof.pre q2 1 (Cash.Proof.pre q4 1 q124))
                      let q632 := Cash.Proof.leaf ⟨2, 0, 0⟩ q631
                      have q633 := Cash.Proof.preL q9 _ _ _ 1 (@Cash.Proof.preL _ _ q2 q37 q54 _ 1 (@Cash.Proof.preL _ _ q4 q14 q54 q124 1 (@Cash.Proof.preR _ _ q5 q14 _ q14 1 (@Cash.Proof.epsR (Hy ℝ) q8 q14))))
                      have q634 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q633 rfl
                      have q635 := Cash.Proof.mulR _ _ _ _ _ _ q19 q634 (@Cash.Proof.aj _ _ _ _)
                      have q636 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q449 rfl
                      have q637 := Cash.Proof.mulR _ _ _ _ _ _ q20 q636 (@Cash.Proof.aj _ _ _ q442)
                      let q638 := Cash.Proof.leaf ⟨0, 1, 0⟩ q631
                      let q639 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) q638
                      let q640 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q11) q442
                      have q641 := Cash.Proof.mulL _ _ _ _ _ _ q635 q637 (@Cash.Proof.ajs (Hy ℝ) q8 q639 q640)
                      have q642 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q441) rfl
                      have q643 := Cash.Proof.mulL _ _ _ _ _ _ q113 q642 (@Cash.Proof.aj _ _ _ q442)
                      have q644 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q631) rfl
                      have q645 := Cash.Proof.mulL _ _ _ _ _ _ q114 q644 (@Cash.Proof.aj _ _ _ q638)
                      have q646 := Cash.Proof.mulL _ _ _ _ _ _ q643 q645 (@Cash.Proof.aj (Hy ℝ) q8 q640 q639)
                      have q647 := @Cash.Proof.cLeaf (Hy ℝ) q8 q441 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q648 := Cash.Proof.both _ _ _ _ _ _ _ q116 q647 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q649 := @Cash.Proof.cLeaf (Hy ℝ) q8 q631 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                      have q650 := Cash.Proof.both _ _ _ _ _ _ _ q117 q649 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q651 := Cash.Proof.both _ _ _ _ _ _ _ q648 q650 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      let q655 := Cash.Proof.leaf ⟨2, 0, 0⟩ q15
                      let q656 := Cash.Proof.leaf ⟨0, 2, 0⟩ q631
                      have q658 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q49) rfl
                      have q659 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q54) rfl
                      have q660 := Cash.Proof.mulL _ _ _ _ _ _ q658 q659 (@Cash.Proof.aj _ _ _ _)
                      let q661 := Cash.Proof.leaf ⟨2, 0, 0⟩ q49
                      let q662 := Cash.Proof.leaf ⟨0, 2, 0⟩ q54
                      have q663 := @Cash.Proof.aj (Hy ℝ) q8 q133 (Cash.Proof.node q661 q662)
                      have q664 := Cash.Proof.hmul _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q94)) (@Cash.Proof.hpos (Hy ℝ) q8 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q137 q660 q663)
                      let q665 := Cash.Proof.node q655 q661
                      let q666 := Cash.Proof.node q656 q662
                      have q667 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Hy ℝ) q8 q655 q661) (@Cash.Proof.aj (Hy ℝ) q8 q656 q662) (@Cash.Proof.aj (Hy ℝ) q8 q665 q666)
                      let q668 := Cash.Proof.node q665 q666
                      have q669 := Cash.Proof.left1 _ _ _ _ _ q667 (@Cash.Proof.aj (Hy ℝ) q8 q603 q668)
                      have q670 := @Cash.Proof.aj (Hy ℝ) q8 q133 (Cash.Proof.node q603 q668)
                      let q673 := Cash.Proof.node q12 q638
                      have q674 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q11) rfl
                      have q675 := Cash.Proof.preL q9 _ _ _ 1 (@Cash.Proof.preL _ _ q2 q10 q124 _ 1 (@Cash.Proof.preL _ _ q4 _ q124 q124 1 (@Cash.Proof.epsL _ _ q124)))
                      have q676 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q675 rfl
                      have q677 := Cash.Proof.mulR _ _ _ _ _ _ q674 q676 (@Cash.Proof.aj (Hy ℝ) q8 q12 q638)
                      let q679 := Cash.Proof.node q53 q428
                      have q682 := @Cash.L.weaken (Hy ℝ) _ q75 1 3 rfl (Cash.L.refute _ _ q152)
                      have q684 := fun (q680 : q5 = 0) => have q681 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q206 q680 :); have q683 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q681) (Cash.L.negD _ _ _ q62 q682) :);
                        (Cash.L.botD _ q683 :)
                      have q686 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q128 rfl
                      have q687 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q8 q5) (@Cash.Proof.normAtom (Hy ℝ) q8 q13) q686
                      have q688 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Hy ℝ) q8) (Cash.Proof.normNeg _ _ _ q687 q424) (@Cash.Proof.aj (Hy ℝ) q8 q53 q428)
                      have q692 := fun (q678 : Cash.L.D q679 3) => have q691 := (fun (q685 : q5 * q13 = 1) => have q689 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q688 q685 :); have q690 := (Cash.L.intersect _ 4 _
                        (Cash.L.packD _ _ q689) q678 :); (Cash.L.botD _ q690 :) :); (Or.elim (And.right (And.right q197)) q684 q691 :)
                      have q694 := fun (q672 : Cash.L.D q673 3) => Cash.L.Product.conflict _ _ _ q677 _ _ _ (@Cash.L.topD (Hy ℝ) q8 q12) (Cash.L.refute _ _ q692) q672 rfl
                      have q695 := @Cash.L.unpackD (Hy ℝ) q8 q673 Cash.Proof.Kind.eq (Cash.L.refute _ _ q694)
                      have q696 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q11) rfl
                      have q697 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q631) rfl
                      have q698 := Cash.Proof.mulL _ _ _ _ _ _ q696 q697 (@Cash.Proof.aj _ _ _ q632)
                      let q700 := Cash.Proof.node (Cash.Proof.node q53 q558) (Cash.Proof.node q50 (Cash.Proof.node q55 q126))
                      have q701 := Cash.Proof.mulL _ _ _ _ _ _ (@Cash.Proof.mulR _ _ q53 q126 q53 q53 q126 _ q445 (@Cash.Proof.mLeaf _ _ _ q14 q14 _ _ _ (@Cash.Proof.epsL (Hy ℝ) q8 q14) (@Eq.refl Bool true))
                        (@Cash.Proof.aj _ _ q53 q126)) q491 (@Cash.Proof.both _ _ q53 q126 q558 q493 _ _ q700 (@Cash.Proof.aj _ _ q53 q558) (@Cash.Proof.right1 _ _ q50 q55 q126 _ _ (@Cash.Proof.ajs _ _ q126 q55) (@Cash.Proof.aj _ _ q50 _))
                        (@Cash.Proof.aj _ _ _ _))
                      have q705 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q485) rfl
                      have q706 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q124) rfl
                      have q707 := Cash.Proof.mulL _ _ _ _ _ _ q705 q706 (@Cash.Proof.aj _ _ _ _)
                      let q708 := Cash.Proof.leaf ⟨0, 4, 0⟩ q485
                      let q709 := Cash.Proof.node q708 (Cash.Proof.leaf ⟨4, 0, 0⟩ q124)
                      have q710 := Cash.Proof.mulL _ _ _ _ _ _ q137 q707 (@Cash.Proof.aj (Hy ℝ) q8 q133 q709)
                      have q711 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q14) rfl
                      have q712 := Cash.Proof.mulL _ _ _ _ _ _ q659 q711 (@Cash.Proof.aj _ _ q662 _)
                      let q713 := Cash.Proof.leaf ⟨0, 4, 0⟩ q14
                      let q714 := Cash.Proof.node q662 q713
                      have q715 := Cash.Proof.mulL _ _ _ _ _ _ q658 q712 (@Cash.Proof.aj (Hy ℝ) q8 q661 q714)
                      let q716 := Cash.Proof.node q133 q709
                      have q717 := @Cash.Proof.aj (Hy ℝ) q8 q716 (Cash.Proof.node q661 q714)
                      let q719 := Cash.Proof.node q632 q662
                      have q720 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (Hy ℝ) q8 q632 q662) (@Cash.Proof.aj (Hy ℝ) q8 q719 q713)
                      let q721 := Cash.Proof.node q719 q713
                      have q722 := Cash.Proof.right1 _ _ _ _ _ q720 (@Cash.Proof.aj (Hy ℝ) q8 q661 q721)
                      let q723 := Cash.Proof.leaf ⟨0, 2, 0⟩ q11
                      let q724 := Cash.Proof.node q661 q721
                      have q725 := Cash.Proof.left1 _ _ _ _ _ q722 (@Cash.Proof.aj (Hy ℝ) q8 q723 q724)
                      let q726 := Cash.Proof.node q723 q724
                      have q727 := Cash.Proof.right1 _ _ _ _ _ q725 (@Cash.Proof.aj (Hy ℝ) q8 q716 q726)
                      have q729 := @Cash.Proof.aLeaf (Hy ℝ) q8 q124 (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                      let q730 := Cash.Proof.leaf ⟨6, 0, 0⟩ q124
                      have q731 := Cash.Proof.left1 _ _ _ _ _ q729 (@Cash.Proof.aj (Hy ℝ) q8 q708 q730)
                      let q732 := Cash.Proof.node q708 q730
                      have q733 := Cash.Proof.both _ _ _ _ _ _ _ q57 q731 (@Cash.Proof.azl (Hy ℝ) q8 q732)
                      have q734 := Cash.Proof.left0 _ _ _ _ _ q733 (@Cash.Proof.aj (Hy ℝ) q8 q732 q726)
                      have q735 := @Cash.L.unpackD (Hy ℝ) q8 q679 Cash.Proof.Kind.eq (Cash.L.refute _ _ q692)
                      have q736 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL (Hy ℝ) q8 Cash.Proof.eps) rfl
                      have q737 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Hy ℝ) q8 q124) rfl
                      have q738 := Cash.Proof.mulL _ _ _ _ _ _ q736 q737 (@Cash.Proof.aj _ _ _ _)
                      have q740 := @Cash.Proof.aLeaf (Hy ℝ) q8 q49 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                      let q741 := Cash.Proof.leaf ⟨4, 0, 0⟩ q49
                      have q742 := Cash.Proof.left1 _ _ _ _ _ q740 (@Cash.Proof.aj (Hy ℝ) q8 q655 q741)
                      have q743 := @Cash.Proof.cLeaf (Hy ℝ) q8 q631 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q744 := @Cash.Proof.aLeaf (Hy ℝ) q8 q54 (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨0, 4, 0⟩) rfl
                      have q745 := Cash.Proof.both _ _ _ _ _ _ _ q743 q744 (@Cash.Proof.azl _ _ _)
                      have q746 := @Cash.Proof.aj (Hy ℝ) q8 (Cash.Proof.leaf ⟨0, 4, 0⟩ q54) q713
                      let q747 := Cash.Proof.node q655 q741
                      let q748 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ q54) q713
                      have q749 := Cash.Proof.both _ _ _ _ _ _ _ q742 (Cash.Proof.right0 _ _ _ _ _ q745 q746) (@Cash.Proof.aj (Hy ℝ) q8 q747 q748)
                      have q750 := @Cash.Proof.aLeaf (Hy ℝ) q8 q11 (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨0, 3, 0⟩) rfl
                      let q751 := Cash.Proof.leaf ⟨0, 3, 0⟩ q11
                      have q752 := Cash.Proof.left0 _ _ _ _ _ q750 (@Cash.Proof.aj (Hy ℝ) q8 q751 q475)
                      let q753 := Cash.Proof.node q751 q475
                      let q754 := Cash.Proof.node q747 q748
                      have q755 := Cash.Proof.both _ _ _ _ _ _ _ q752 q749 (@Cash.Proof.aj (Hy ℝ) q8 q753 q754)
                      have q756 := @Cash.Proof.aj (Hy ℝ) q8 (Cash.Proof.node q133 q732) (Cash.Proof.node q753 q754)
                      have q757 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Hy ℝ) q8 q133 q732) q755 q756
                      have q759 := @Cash.Proof.aLeaf (Hy ℝ) q8 q11 (⟨2, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q760 := @Cash.Proof.aLeaf (Hy ℝ) q8 q441 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q761 := Cash.Proof.both _ _ _ _ _ _ _ q759 q760 (@Cash.Proof.aj (Hy ℝ) q8 q602 q614)
                      have q762 := @Cash.Proof.aLeaf (Hy ℝ) q8 q49 (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q763 := Cash.Proof.right1 _ _ _ _ _ q762 (@Cash.Proof.aj (Hy ℝ) q8 q655 q661)
                      have q764 := @Cash.Proof.aLeaf (Hy ℝ) q8 q54 (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) rfl
                      have q765 := @Cash.Proof.right0 (Hy ℝ) _ (Cash.Proof.leaf ⟨0, 4, 0⟩ q54) q713 q579 q662 q714 q764 (@Cash.Proof.aj (Hy ℝ) q8 q662 q713)
                      have q766 := Cash.Proof.both _ _ _ _ _ _ _ q763 q765 (@Cash.Proof.aj (Hy ℝ) q8 q665 q714)
                      let q767 := Cash.Proof.node q602 q614
                      let q768 := Cash.Proof.node q665 q714
                      have q769 := Cash.Proof.both _ _ _ _ _ _ _ q761 q766 (@Cash.Proof.aj (Hy ℝ) q8 q767 q768)
                      let q770 := Cash.Proof.node q627 q730
                      have q771 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Hy ℝ) q8 q627 q730) (@Cash.Proof.aj (Hy ℝ) q8 q708 q770)
                      let q772 := Cash.Proof.node q708 q770
                      have q773 := Cash.Proof.both _ _ _ _ _ _ _ q61 q771 (@Cash.Proof.azl (Hy ℝ) q8 q772)
                      have q774 := @Cash.Proof.aj (Hy ℝ) q8 q772 (Cash.Proof.node q767 q768)
                      have q776 := @Cash.Proof.cLeaf (Hy ℝ) q8 q485 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                      have q777 := @Cash.Proof.cLeaf (Hy ℝ) q8 q24 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q778 := @Cash.Proof.cLeaf (Hy ℝ) q8 q124 (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                      have q779 := Cash.Proof.both _ _ _ _ _ _ _ q777 q778 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q780 := @Cash.Proof.both (Hy ℝ) _ q577 q586 q708 q770 Cash.Proof.z Cash.Proof.z Cash.Proof.z q776 q779 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q781 := @Cash.Proof.right1 (Hy ℝ) _ q602 q614 q475 Cash.Proof.z q602 q597 (@Cash.Proof.azr (Hy ℝ) q8 q602)
                      have q782 := @Cash.Proof.cLeaf (Hy ℝ) q8 q49 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q783 := @Cash.Proof.right1 (Hy ℝ) _ q655 q661 q578 Cash.Proof.z q655 q782 (@Cash.Proof.azr (Hy ℝ) q8 q655)
                      have q784 := @Cash.Proof.cLeaf (Hy ℝ) q8 q54 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                      have q785 := @Cash.Proof.cLeaf (Hy ℝ) q8 q14 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                      have q786 := Cash.Proof.both _ _ _ _ _ _ _ q784 q785 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)
                      have q787 := @Cash.Proof.both (Hy ℝ) _ q578 q588 q665 q714 q655 Cash.Proof.z q655 q783 q786 (@Cash.Proof.azr (Hy ℝ) q8 q655)
                      have q788 := @Cash.Proof.both (Hy ℝ) _ q475 q590 q767 q768 q602 q655 (Cash.Proof.node q602 q655) q781 q787 (@Cash.Proof.aj (Hy ℝ) q8 q602 q655)
                      have q789 := @Cash.Proof.azl (Hy ℝ) q8 (Cash.Proof.node q602 q655)
                      have q792 := fun (q1 : ¬q2 / 2 ≤ hnatCast (logUnit n * rolls) * q4 / q5) => have q42 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q41 (@Cash.Proof.negLE _ _ _ _ q1) :); have q121 := (fun (q6 : Cash.L.D q17 6) =>
                        have q119 := (Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos (Hy ℝ) q8 (⟨1, 0, 1⟩) rfl) q115 (Cash.L.negD _ _ _ q118 q6) :); (Cash.L.Product.conflict _ _ _ q21 2 _ _ (Cash.L.negD _ _ 1 q47 (Cash.L.packD _ _ q42))
                        (Cash.L.refute _ _ q112) q119 rfl :) :); have q122 := (@Cash.L.unpackD (Hy ℝ) q8 q17 Cash.Proof.Kind.gt (Cash.L.refute _ _ q121) :); have q219 := (Cash.L.negD _ _ 2 q218 (Cash.L.negD _ _ 1 q47
                        (Cash.L.packD _ _ q42)) :); have q223 := (fun (q171 : Cash.L.D q157 6) => have q173 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos (Hy ℝ) q8 (⟨1, 0, 1⟩) rfl) q25 q171 :);
                        (Cash.L.OrderBox.conflict _ _ _ _ _ _ q162 q172 q213 q216 _ _ 1 _ q173 (Cash.L.refute _ _ q212) q219 (@Cash.L.topD (Hy ℝ) q8 q221) (@Eq.refl Bool true) :) :); have q224 := (@Cash.L.weaken (Hy ℝ) _ q157 1 3 rfl
                        (Cash.L.refute _ _ q223) :); have q225 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos (Hy ℝ) q8 (⟨1, 0, 1⟩) rfl) q25 q224 :); have q226 := (fun (q154 : Cash.L.D q160 3) => Cash.L.orClash _ _ _ _ q170 q225 q154 :);
                        have q227 := (@Cash.L.unpackD (Hy ℝ) q8 q160 Cash.Proof.Kind.eq (Cash.L.refute _ _ q226) :); have q234 := (Cash.Proof.heqMul _ _ _ q227 (Cash.Proof.mulL _ _ _ _ _ _ q232 q228 q233) :);
                        have q247 := (Cash.Proof.hadd _ _ _ _ _ q234 q246 (@Cash.Proof.both _ _ _ q166 q245 q143 _ _ _ (@Cash.Proof.left1 _ _ q231 q165 q245 _ _ (@Cash.Proof.aj _ _ q165 q245) (@Cash.Proof.aj _ _ q231 _))
                        (@Cash.Proof.aj _ _ q166 q143) (@Cash.Proof.aj _ _ _ _)) :); have q288 := (fun (q286 : Cash.L.D q177 6) => Cash.L.Product.conflict _ _ _ q29 _ _ _ q190 (Cash.L.refute _ _ q223) q286 rfl :); have q290 := (fun
                        (q285 : Cash.L.D q12 6) => Cash.L.Product.conflict _ _ _ q32 _ _ _ (Cash.L.refute _ _ q288) (Cash.L.refute _ _ q192) q285 rfl :); have q292 := (fun (q284 : Cash.L.D q46 6) => Cash.L.Product.conflict _ _ _ q35 _ _ _
                        (Cash.L.refute _ _ q290) (Cash.L.refute _ _ q210) q284 rfl :); have q293 := (@Cash.L.weaken (Hy ℝ) _ q46 1 3 rfl (Cash.L.refute _ _ q292) :); have q295 := (fun (q272 : Cash.L.D q275 3) =>
                        Cash.L.orClash _ _ _ _ q283 q293 (@Cash.L.negD _ _ q275 _ 3 (@Cash.Proof.both _ _ _ q274 _ _ _ _ _ (@Cash.Proof.both _ _ q245 q220 q240 q280 _ _ _ q238 q215 (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z))
                        (@Cash.Proof.cLeaf _ _ q273 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)) q272) :); have q296 := (@Cash.L.unpackD (Hy ℝ) q8 q275 Cash.Proof.Kind.eq (Cash.L.refute _ _ q295) :);
                        have q303 := (Cash.Proof.heqMul _ _ _ q296 (Cash.Proof.mulL _ _ _ _ _ _ q300 q297 q302) :); have q314 := (@Cash.L.weaken (Hy ℝ) _ q12 1 3 rfl (Cash.L.refute _ _ q290) :); have q320 := (fun (q304 : Cash.L.D q307 3) =>
                        Cash.L.orClash _ _ _ _ q313 q314 (Cash.L.negD _ _ _ q318 q304) :); have q321 := (@Cash.L.unpackD (Hy ℝ) q8 q307 Cash.Proof.Kind.eq (Cash.L.refute _ _ q320) :); have q327 := (Cash.Proof.heqMul _ _ _ q321
                        (Cash.Proof.mulL _ _ _ _ _ _ q322 q325 q326) :); have q328 := (Cash.Proof.hadd _ _ _ _ _ q303 q327 (@Cash.Proof.both _ _ _ q301 q250 _ _ q310 _ (@Cash.Proof.left1 _ _ q240 q280 q250 _ _ (@Cash.Proof.aj _ _ q280 q250)
                        (@Cash.Proof.aj _ _ q240 _)) (@Cash.Proof.right1 _ _ q310 q274 q301 _ q310 q279 (@Cash.Proof.azr _ _ q310)) (@Cash.Proof.aj _ _ _ q310)) :); have q336 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q271 q328 q335 :);
                        have q346 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q247 q336 (Cash.Proof.both _ _ _ _ _ _ _ q340 q344 q345) :); have q350 := (@Cash.L.weaken (Hy ℝ) _ q177 1 3 rfl (Cash.L.refute _ _ q288) :);
                        have q356 := (fun (q347 : Cash.L.D q348 3) => Cash.L.orClash _ _ _ _ q349 q350 (Cash.L.negD _ _ _ q354 q347) :); have q357 := (@Cash.L.unpackD (Hy ℝ) q8 q348 Cash.Proof.Kind.eq (Cash.L.refute _ _ q356) :);
                        have q363 := (Cash.Proof.heqMul _ _ _ q357 (Cash.Proof.mulL _ _ _ _ _ _ q358 q361 q362) :); have q371 := (fun (q368 : Cash.L.D q221 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q162 q172 q213 q216 _ _ 1 _ q369
                        (Cash.L.refute _ _ q292) q219 q368 rfl :); have q372 := (@Cash.L.unpackD (Hy ℝ) q8 q221 Cash.Proof.Kind.gt (Cash.L.refute _ _ q371) :); have q373 := (Cash.Proof.hadd _ _ _ _ _ q367 q372
                        (@Cash.Proof.left0 _ _ q106 _ q221 _ _ (@Cash.Proof.right1 _ _ q156 q220 q106 _ _ (@Cash.Proof.aj _ _ q106 q220) (@Cash.Proof.aj _ _ q156 _)) (@Cash.Proof.aj _ _ _ _)) :);
                        have q378 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q373 q377 (@Cash.Proof.left1 _ _ _ _ q81 _ _ q105 (@Cash.Proof.azr _ _ _)) :); have q379 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q363 q378
                        (@Cash.Proof.left0 _ _ q159 _ _ _ _ (@Cash.Proof.right1 _ _ q156 _ q159 _ _ (@Cash.Proof.aj _ _ q159 _) (@Cash.Proof.aj _ _ q156 _)) (@Cash.Proof.aj _ _ _ _)) :);
                        have q389 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q346 q379 q388 :); have q391 := (Cash.L.negD _ _ 1 q390 (Cash.L.packD _ Cash.Proof.Kind.gt q389) :); have q394 := (fun (q132 : Cash.L.D
                        (Cash.Proof.node q53 q125) 5) => have q392 := (Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos (Hy ℝ) q8 (⟨2, 0, 0⟩) rfl) q72 (@Cash.L.negD _ _ _ _ 5 q69 q132) :);
                        (Cash.L.OrderBox.conflict _ _ _ _ _ _ q139 q134 q135 q144 _ _ _ 1 (Cash.L.refute _ _ q152) q153 q392 (Cash.L.negD _ _ 2 q147 q391) (@Eq.refl Bool true) :) :);
                        have q413 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q234 q336 (Cash.Proof.both _ _ _ _ _ _ _ q411 q342 q412) :); have q418 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q413 q379 q417 :);
                        have q419 := (Cash.L.negD _ _ 1 q407 (Cash.L.packD _ Cash.Proof.Kind.gt q418) :); have q421 := (fun (q395 : Cash.L.D (Cash.Proof.node q53 q126) 6) => have q406 := (Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos (Hy ℝ) q8
                        (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q401 q402 q403) (Cash.L.negD _ _ _ q405 q395) :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ q278 q164 q397 q398 _ _ _ 2 (@Cash.L.topD (Hy ℝ) q8 q196) q400 q406 q419
                        (@Eq.refl Bool true) :) :); have q423 := (fun (q123 : Cash.L.D (Cash.Proof.node (Cash.Proof.node q53 (Cash.Proof.leaf ⟨1, 0, 0⟩ q124)) (Cash.Proof.node q125 q126)) 5) => Cash.L.Product.conflict _ _ _ q131 _ _ _
                        (Cash.L.refute _ _ q394) (Cash.L.refute _ _ q421) q123 rfl :); have q429 := (@Cash.L.unpackD (Hy ℝ) q8 (Cash.Proof.node (Cash.Proof.node q74 q428) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q54) (Cash.Proof.leaf
                        ⟨2, 0, 0⟩ q14))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q427 (Cash.L.refute _ _ q423)) :); have q437 := (Cash.Proof.hmul _ _ _ _ _ q429 (@Cash.Proof.hpos (Hy ℝ) q8 (⟨2, 0, 0⟩) rfl)
                        (Cash.Proof.mulL _ _ _ _ _ _ q431 q433 q436) :); have q460 := (fun (q454 : q2 = 0) => have q458 := (@Cash.Proof.certify (Hy ℝ) _ Cash.Proof.Kind.eq q2 0 q439 q457 q454 :); have q459 := (Cash.L.intersect _ 4 3
                        (Cash.L.packD _ _ q458) (Cash.L.negD _ _ _ q455 q224) :); (Cash.L.botD _ q459 :) :); have q465 := (fun (q453 : Cash.L.D q440 1) => have q464 := (fun (q461 : 1 ≤ q2) =>
                        have q462 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q2 _ q157 q74 _ (@Cash.Proof.normAtom (Hy ℝ) q8 q2) q89 (@Cash.Proof.ajs _ _ q157 q74)) q461 :); have q463 := (Cash.L.intersect _ 5 2
                        (Cash.L.packD _ _ q462) (@Cash.L.negD _ _ q440 _ 1 (@Cash.Proof.both _ _ q53 q439 q74 q157 _ _ _ q67 (@Cash.Proof.cLeaf _ _ q24 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Hy ℝ) q8 Cash.Proof.z)) q453) :);
                        (Cash.L.botD _ q463 :) :); (Or.elim (Cash.L.HRules.hnatGap rolls) q460 q464 :) :); have q467 := (fun (q438 : Cash.L.D q444 2) => Cash.L.Product.conflict _ _ _ q452 _ _ _ (Cash.L.refute _ _ q465)
                        (Cash.L.refute _ _ q394) q438 rfl :); have q468 := (@Cash.L.unpackD (Hy ℝ) q8 q444 Cash.Proof.Kind.ge (Cash.L.refute _ _ q467) :); have q477 := (Cash.Proof.hmul _ _ _ _ _ q468 (@Cash.Proof.hpos (Hy ℝ) q8
                        (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q470 q473 q476) :); have q483 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q437 q477 (Cash.Proof.both _ _ _ _ _ _ _ q479 q481 q482) :);
                        have q520 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ (Cash.Proof.hmul _ _ _ _ _ q504 q505 q508) q346 (Cash.Proof.both _ _ _ _ _ _ _ q518 q515 q519) :);
                        have q537 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q363 (Cash.Proof.hmul _ _ _ _ _ q533 q505 q536) (@Cash.Proof.both _ _ q159 _ _ _ _ _ _ (@Cash.Proof.ajs _ _ q159 _) (@Cash.Proof.left1 _ _ q306 q252 _ _ _
                        (@Cash.Proof.ajs _ _ q252 _) (@Cash.Proof.aj _ _ q306 _)) (@Cash.Proof.aj _ _ _ _)) :); have q538 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q537 q372 (@Cash.Proof.left0 _ _ _ _ q221 _ _
                        (@Cash.Proof.both _ _ _ q159 q156 q220 _ _ _ (@Cash.Proof.aj _ _ _ q156) (@Cash.Proof.aj _ _ q159 q220) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _)) :);
                        have q549 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q520 q538 q548 :); have q550 := (Cash.L.negD _ _ 1 q496 (Cash.L.packD _ Cash.Proof.Kind.gt q549) :); have q552 := (fun
                        (q492 : Cash.L.D q493 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q51 q139 q494 q495 _ _ _ 2 (@Cash.L.topD (Hy ℝ) q8 q50) (Cash.L.refute _ _ q152) q492 q550 rfl :); have q569 := (fun (q484 : Cash.L.D q486 6) =>
                        have q567 := (Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos (Hy ℝ) q8 (⟨2, 0, 0⟩) rfl) q559 (Cash.L.negD _ _ _ q566 q484) :); (Cash.L.Product.conflict _ _ _ q491 _ _ _ (Cash.L.refute _ _ q552)
                        (Cash.L.refute _ _ q421) q567 rfl :) :); have q570 := (@Cash.L.unpackD (Hy ℝ) q8 q486 Cash.Proof.Kind.gt (Cash.L.refute _ _ q569) :); have q582 := (Cash.Proof.hmul _ _ _ _ _ q570 (@Cash.Proof.hpos (Hy ℝ) q8
                        (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q573 q576 q581) :); have q593 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q483 q582 (Cash.Proof.both _ _ _ _ _ _ _ q587 q591 q592) :);
                        have q613 := (fun (q601 : Cash.L.D (Cash.Proof.node q440 (Cash.Proof.node q603 q493)) 1) => Cash.L.Product.conflict _ _ _ q611 _ 5 _ (Cash.L.refute _ _ q465) (Cash.L.packD _ _ q94) q601 rfl :);
                        have q616 := (@Cash.L.unpackD (Hy ℝ) q8 (Cash.Proof.node (Cash.Proof.node q74 q157) (Cash.Proof.node q615 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q49) q75))) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q600
                        (Cash.L.refute _ _ q613)) :); have q629 := (Cash.Proof.hmul _ _ _ _ _ q616 (@Cash.Proof.hpos (Hy ℝ) q8 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q618 q626 q628) :); have q654 := (fun (q630 : Cash.L.D
                        (Cash.Proof.node q615 (Cash.Proof.node q16 q632)) 5) => have q652 := (Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos (Hy ℝ) q8 (⟨1, 0, 1⟩) rfl) q646 (Cash.L.negD _ _ _ q651 q630) :);
                        (Cash.L.Product.conflict _ _ _ q641 2 _ _ (Cash.L.negD _ _ 1 q47 (Cash.L.packD _ _ q42)) (Cash.L.refute _ _ q552) q652 rfl :) :); have q657 := (@Cash.L.unpackD (Hy ℝ) q8 (Cash.Proof.node q603
                        (Cash.Proof.node q655 q656)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q651 (Cash.L.refute _ _ q654)) :); have q671 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q657 q664 (Cash.Proof.right1 _ _ _ _ _ q669 q670) :);
                        have q703 := (fun (q699 : Cash.L.D q700 2) => Cash.L.Product.conflict _ _ _ q701 5 _ _ (Cash.L.packD _ _ q94) (Cash.L.refute _ _ q421) q699 rfl :); have q704 := (@Cash.L.unpackD (Hy ℝ) q8 q700 Cash.Proof.Kind.ge
                        (Cash.L.refute _ _ q703) :); have q718 := (Cash.Proof.hmul _ _ _ _ _ q704 (@Cash.Proof.hpos (Hy ℝ) q8 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q710 q715 q717) :);
                        have q728 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q695 q698) q718 q727 :); have q739 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q728 (Cash.Proof.heqMul _ _ _ q735 q738) q734 :);
                        have q758 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q671 q739 q757 :); have q775 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q629 q758
                        (Cash.Proof.both _ _ _ _ _ _ _ q773 q769 q774) :); have q790 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q593 q775 (Cash.Proof.both _ _ _ _ _ _ _ q780 q788 q789) :);
                        have q791 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q122 q790 q118 :); (Cash.Proof.hfalse q791 :)
                      exact Classical.byContradiction q792)
                   | (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q3 : (Hy ℝ) := hnatCast n
                      let q4 : (Hy ℝ) := hnatCast rolls
                      have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q7 : (Cash.Proof.Setup (Hy ℝ)) := { f := instFieldHy, o := instLinearOrderHy, h := q6 }
                      let q8 : (Hy ℝ) := hnatCast (logUnit n)
                      let q9 := Cash.Proof.pre (hlog 2) 1 Cash.Proof.eps
                      let q10 := Cash.Proof.pre q8 1 q9
                      let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                      let q12 := Cash.Proof.pre (Cash.L.Lg q11) 1 Cash.Proof.eps
                      let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                      have q14 := @Cash.L.linkAtom (Hy ℝ) q7 Cash.L.HRules.hyperLaw q11
                      have q16 := Cash.Proof.preL q8 _ _ _ 1 (@Cash.Proof.epsL (Hy ℝ) q7 q9)
                      have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                      let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 1 Cash.Proof.eps)
                      have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ q4 _ _ _ _ (@Cash.Proof.normAtom _ _ q4) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _))
                        (@Cash.Proof.azr _ _ _)) (Cash.NSARules.nat_nonneg rolls)
                      let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 (Cash.Proof.pre q8 1 Cash.Proof.eps))
                      let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 q10)
                      let q25 := q3⁻¹
                      have q26 := @Cash.Proof.epsL (Hy ℝ) q7 (Cash.Proof.pre q25 1 Cash.Proof.eps)
                      have q27 := Cash.Proof.preL q8 _ _ _ 1 (Cash.Proof.preL (hlog 2) _ _ _ 1 q26)
                      have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q4 _ _ _ 1 q27) rfl
                      have q30 := And.right (And.right (@Cash.Rules.inv_rule (Hy ℝ) q7 q3))
                      have q36 := @Cash.Proof.cLeaf (Hy ℝ) q7 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q7 q3) q36
                      have q38 := @Cash.Proof.azl (Hy ℝ) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                      have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Hy ℝ) q7) q37 q38
                      have q42 := @Cash.L.linkAtom (Hy ℝ) q7 Cash.L.HRules.hyperLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                      have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Hy ℝ) q7 Cash.Proof.eps) rfl
                      have q44 := Cash.L.packD _ _ (@Cash.Proof.hpos (Hy ℝ) q7 (⟨1, 0, 0⟩) rfl)
                      have q45 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos (Hy ℝ) q7 (⟨2, 0, 0⟩) rfl) q43 q44
                      have q46 := @Cash.Proof.cLeaf (Hy ℝ) q7 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                      have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat (Hy ℝ) q7 2) q46
                      have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q7 q3) q47 (@Cash.Proof.ajs _ _ _ _)
                      have q49 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q48 a
                      have q50 := @Cash.Proof.cLeaf (Hy ℝ) q7 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                      have q51 := Cash.Proof.both _ _ _ _ _ _ _ q50 q36 (@Cash.Proof.azl (Hy ℝ) q7 Cash.Proof.z)
                      have q52 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Hy ℝ) q7 Cash.Proof.eps) rfl
                      have q53 := @Cash.Proof.epsR (Hy ℝ) q7 (Cash.Proof.pre q3 1 Cash.Proof.eps)
                      have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q53 rfl
                      have q55 := Cash.Proof.mulL _ _ _ _ _ _ q52 q54 (@Cash.Proof.aj _ _ _ _)
                      have q56 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos (Hy ℝ) q7 (⟨1, 0, 1⟩) rfl) q55 (Cash.L.negD _ _ 5 q51 (Cash.L.packD _ _ q49))
                      have q57 := @Cash.Proof.cLeaf (Hy ℝ) q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q58 := @Cash.Proof.cLeaf (Hy ℝ) q7 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                      have q59 := Cash.Proof.both _ _ _ _ _ _ _ q57 q58 (@Cash.Proof.azl (Hy ℝ) q7 Cash.Proof.z)
                      have q60 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL (Hy ℝ) q7 Cash.Proof.eps) rfl
                      have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
                      have q62 := Cash.Proof.mulL _ _ _ _ _ _ q60 q61 (@Cash.Proof.aj _ _ _ _)
                      have q63 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos (Hy ℝ) q7 (⟨2, 0, 0⟩) rfl) q62 (Cash.L.negD _ _ _ q59 q56)
                      have q64 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q7 q3) (@Cash.Proof.normAtom (Hy ℝ) q7 (hlog q3))
                      have q65 := @Cash.Proof.azl (Hy ℝ) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                      have q66 := @Cash.Proof.cLeaf (Hy ℝ) q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (hlog q3) 1 Cash.Proof.eps)
                      have q68 := Cash.Proof.left0 _ _ _ _ _ q66 (@Cash.Proof.azl (Hy ℝ) q7 q67)
                      have q69 := @Cash.Proof.cLeaf (Hy ℝ) q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q70 := @Cash.Proof.cLeaf (Hy ℝ) q7 (Cash.Proof.pre (hlog q3) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q71 := Cash.Proof.both _ _ _ _ _ _ _ q69 q70 (@Cash.Proof.azl (Hy ℝ) q7 Cash.Proof.z)
                      have q72 := @Cash.L.topD (Hy ℝ) q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                        (hlog q3) 1 Cash.Proof.eps)))
                      have q74 := fun (q41 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q64 q42 (Cash.Proof.left0 _ _ _ _ _ q50 q65) q68 _ _ _ 7 q41 q45 q63
                        (Cash.L.negD _ _ _ q71 q72) (@Eq.refl Bool true)
                      have q76 := fun (q35 : q3 ≤ 0) => have q40 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q39 q35 :); have q75 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q40) (Cash.L.negD _ _ _ q36 (Cash.L.refute _ _ q74)) :);
                        (Cash.L.botD _ q75 :)
                      have q77 := fun (q29 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q25 1 Cash.Proof.eps)) 6) => have q34 := (fun (q31 : 0 < q25) => have q32 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                        (@Cash.Proof.normSub _ _ q25 _ _ _ _ (@Cash.Proof.normAtom _ _ q25) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) q31 :);
                        have q33 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q32) q29 :); (Cash.L.botD _ q33 :) :); (Or.elim (And.left q30) q34 q76 :)
                      let q79 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 (Cash.Proof.pre q8 1 (Cash.Proof.pre (hlog 2) 1 (Cash.Proof.pre q25 1 Cash.Proof.eps))))
                      have q80 := @Cash.L.linkAtom (Hy ℝ) q7 Cash.L.HRules.hyperLaw q79
                      have q81 := @Cash.Proof.epsR (Hy ℝ) q7 (Cash.Proof.pre q8 1 Cash.Proof.eps)
                      have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q4 _ _ _ 1 q81) rfl
                      have q83 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q7 q8) (@Cash.Proof.normAtom (Hy ℝ) q7 q4) q82
                      have q84 := Eq.trans (Cash.NSARules.nat_mul (logUnit n) rolls) q83
                      have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q4 _ _ _ 1 q16) rfl
                      have q86 := Cash.Proof.normMul _ _ _ _ _ q84 (@Cash.Proof.normAtom (Hy ℝ) q7 (hlog 2)) q85
                      have q87 := Cash.Proof.normMul _ _ _ _ _ q86 (@Cash.Proof.normAtom (Hy ℝ) q7 q25) q28
                      have q88 := @Cash.Proof.cLeaf (Hy ℝ) q7 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q89 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q7 q4) q88
                      have q90 := @Cash.Proof.aj (Hy ℝ) q7 q79 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))
                      have q91 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule _ _ _ q3) q87) q89 q90
                      let q93 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)
                      have q94 := @Cash.L.linkAtom (Hy ℝ) q7 Cash.L.HRules.hyperLaw q93
                      have q95 := @Cash.Proof.cLeaf (Hy ℝ) q7 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q96 := Cash.Proof.left1 _ _ _ _ _ q95 (@Cash.Proof.azr (Hy ℝ) q7 q79)
                      let q97 := Cash.Proof.pre (Cash.L.Lg q93) 1 Cash.Proof.eps
                      have q98 := @Cash.Proof.cLeaf (Hy ℝ) q7 q97 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q99 := Cash.Proof.pre (Cash.L.Lg q79) 1 Cash.Proof.eps
                      have q100 := @Cash.Proof.azr (Hy ℝ) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q99)
                      let q101 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q99) (Cash.Proof.leaf ⟨0, 1, 0⟩ q97)
                      have q106 := @Cash.L.topD (Hy ℝ) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
                      have q110 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Hy ℝ) q7) (@Cash.Proof.azl (Hy ℝ) q7 Cash.Proof.z)
                      have q111 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q7 q8) q110 (@Cash.Proof.azr (Hy ℝ) q7 q19)
                      have q112 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q111 (Cash.NSARules.nat_nonneg (logUnit n))
                      have q114 := fun (q109 : Cash.L.D q22 2) => Cash.L.Product.conflict _ _ _ q82 5 5 _ (Cash.L.packD _ _ q112) (Cash.L.packD _ _ q20) q109 rfl
                      have q123 := @Cash.Proof.cLeaf (Hy ℝ) q7 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q124 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul _ _ q8 _ q19 _ q11 (@Cash.Proof.normAtom (Hy ℝ) q7 q8) (@Cash.Proof.normAtom (Hy ℝ) q7 (hlog 2)) q17) q123
                      have q125 := @Cash.Proof.ajs (Hy ℝ) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                      have q126 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q7 q3) q124 q125
                      have q127 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q126 (And.right (log_unit n))
                      have q128 := @Cash.Proof.cLeaf (Hy ℝ) q7 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q129 := Cash.Proof.both _ _ _ _ _ _ _ q128 q36 (@Cash.Proof.azl (Hy ℝ) q7 Cash.Proof.z)
                      have q132 := @Cash.Proof.cLeaf (Hy ℝ) q7 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q133 := Cash.Proof.both _ _ _ _ _ _ _ q132 q70 (@Cash.Proof.azl (Hy ℝ) q7 Cash.Proof.z)
                      let q136 := Cash.Proof.pre (Cash.L.Lg q19) 1 Cash.Proof.eps
                      let q137 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)) 1 Cash.Proof.eps
                      let q138 := Cash.Proof.node q13 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q136) (Cash.Proof.leaf ⟨0, 1, 0⟩ q137))
                      have q139 := @Cash.L.linkAtom (Hy ℝ) q7 Cash.L.HRules.hyperLaw q19
                      have q140 := @Cash.L.linkAtom (Hy ℝ) q7 Cash.L.HRules.hyperLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
                      have q141 := @Cash.Proof.aj (Hy ℝ) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q136) (Cash.Proof.leaf ⟨1, 0, 0⟩ q137)
                      have q142 := @Cash.Proof.cLeaf (Hy ℝ) q7 q136 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q143 := @Cash.Proof.cLeaf (Hy ℝ) q7 q137 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q144 := Cash.Proof.both _ _ _ _ _ _ _ q142 q143 (@Cash.Proof.azl (Hy ℝ) q7 Cash.Proof.z)
                      have q145 := Cash.Proof.left1 _ _ _ _ _ q144 (@Cash.Proof.azr (Hy ℝ) q7 q13)
                      have q146 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q139 q140 q14 q17 q141 q145
                      have q150 := @Cash.Proof.cLeaf (Hy ℝ) q7 (Cash.Proof.pre (hlog q3) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q151 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q7 (hlog q3)) q150
                      have q152 := @Cash.Proof.cLeaf (Hy ℝ) q7 (Cash.Proof.pre (hlog q3⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q153 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q7 (hlog q3⁻¹)) q152
                      have q154 := @Cash.Proof.ajs (Hy ℝ) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog q3) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog q3⁻¹) 1 Cash.Proof.eps))
                      have q155 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q151 q153 q154) (And.right (And.right (Cash.L.HRules.inv q3)))
                      have q156 := @Cash.Proof.cLeaf (Hy ℝ) q7 (Cash.Proof.pre (hlog q3⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q157 := Cash.Proof.both _ _ _ _ _ _ _ q156 q70 (@Cash.Proof.azl (Hy ℝ) q7 Cash.Proof.z)
                      let q158 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (hlog q3⁻¹) 1 Cash.Proof.eps)
                      have q159 := @Cash.L.unpackD (Hy ℝ) q7 (Cash.Proof.node q158 q67) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q157 (Cash.L.packD _ _ q155))
                      have q160 := @Cash.Proof.epsR (Hy ℝ) q7 (Cash.Proof.pre (hlog q3⁻¹) 1 Cash.Proof.eps)
                      have q161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q160 rfl
                      have q162 := @Cash.Proof.epsR (Hy ℝ) q7 (Cash.Proof.pre (hlog q3) 1 Cash.Proof.eps)
                      have q163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q162 rfl
                      have q164 := Cash.Proof.mulL _ _ _ _ _ _ q161 q163 (@Cash.Proof.aj _ _ _ _)
                      let q166 := Cash.Proof.pre (Cash.L.Lg q24) 1 Cash.Proof.eps
                      let q167 := Cash.Proof.node (Cash.Proof.node q158 (Cash.Proof.leaf ⟨0, 1, 0⟩ q99)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q166)
                      have q168 := @Cash.L.linkAtom (Hy ℝ) q7 Cash.L.HRules.hyperLaw q24
                      have q169 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther _ _ q3 q3 _ _ (@Cash.Proof.normAtom (Hy ℝ) q7 q3) (@Cash.Proof.normAtom (Hy ℝ) q7 q3) (@Cash.Proof.normAtom (Hy ℝ) q7 q25)) (@Cash.Proof.normAtom (Hy ℝ) q7
                        (hlog q3⁻¹))
                      have q170 := @Cash.Proof.ajs (Hy ℝ) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q166) q158
                      have q171 := @Cash.Proof.cLeaf (Hy ℝ) q7 q166 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q172 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.left0 _ _ _ _ q158 _ _ q156 (@Cash.Proof.azl _ _ _)) q171 q100
                      have q173 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q168 q169 q80 q28 q170 q172
                      have q175 := @Cash.Proof.cLeaf (Hy ℝ) q7 q166 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q176 := @Cash.Proof.cLeaf (Hy ℝ) q7 q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q177 := Cash.Proof.both _ _ _ _ _ _ _ q152 q176 (@Cash.Proof.azl (Hy ℝ) q7 Cash.Proof.z)
                      have q178 := Cash.Proof.both _ _ _ _ _ _ _ q177 q175 (@Cash.Proof.azl (Hy ℝ) q7 Cash.Proof.z)
                      let q183 := Cash.Proof.pre (Cash.L.Lg q22) 1 Cash.Proof.eps
                      let q184 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q137) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q183) (Cash.Proof.leaf ⟨0, 1, 0⟩ q166))
                      have q185 := @Cash.L.linkAtom (Hy ℝ) q7 Cash.L.HRules.hyperLaw q22
                      have q186 := @Cash.Proof.ajs (Hy ℝ) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q183) (Cash.Proof.leaf ⟨1, 0, 0⟩ q137)
                      have q187 := @Cash.Proof.cLeaf (Hy ℝ) q7 q183 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q188 := @Cash.Proof.azl (Hy ℝ) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q166)
                      have q189 := Cash.Proof.both _ _ _ _ _ _ _ q143 (Cash.Proof.left0 _ _ _ _ _ q187 q188) q188
                      have q190 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q185 q140 q168 q85 q186 q189
                      have q192 := @Cash.Proof.cLeaf (Hy ℝ) q7 q137 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q193 := @Cash.Proof.cLeaf (Hy ℝ) q7 q183 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q194 := Cash.Proof.both _ _ _ _ _ _ _ q193 q171 (@Cash.Proof.azl (Hy ℝ) q7 Cash.Proof.z)
                      have q195 := Cash.Proof.both _ _ _ _ _ _ _ q192 q194 (@Cash.Proof.azl (Hy ℝ) q7 Cash.Proof.z)
                      have q201 := @Cash.Proof.azr (Hy ℝ) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q99)
                      have q202 := @Cash.Proof.aj (Hy ℝ) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q136) (Cash.Proof.leaf ⟨0, 1, 0⟩ q99)
                      have q203 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q143 q201) q202
                      have q204 := @Cash.Proof.aj (Hy ℝ) q7 q13 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q136) (Cash.Proof.leaf ⟨0, 1, 0⟩ q99))
                      have q205 := @Cash.Proof.aj (Hy ℝ) q7 (Cash.Proof.node q13 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q136) (Cash.Proof.leaf ⟨0, 1, 0⟩ q99))) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q183) (Cash.Proof.leaf
                        ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog q3) 1 Cash.Proof.eps)))
                      have q206 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q203 q204) q205
                      let q209 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q136) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q183) (Cash.Proof.leaf ⟨1, 0, 0⟩ q97))
                      have q210 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q139 q94 q185 q82 (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q142 (@Cash.Proof.left1 _ _ _ _ _ _ _ q98 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.azl _ _ _))
                      have q211 := @Cash.Proof.cLeaf (Hy ℝ) q7 q136 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q212 := @Cash.Proof.cLeaf (Hy ℝ) q7 q97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q213 := Cash.Proof.both _ _ _ _ _ _ _ q187 q212 (@Cash.Proof.azl (Hy ℝ) q7 Cash.Proof.z)
                      have q214 := Cash.Proof.both _ _ _ _ _ _ _ q211 q213 (@Cash.Proof.azl (Hy ℝ) q7 Cash.Proof.z)
                      have q228 := fun (q1 : ¬hnatCast (logUnit n * rolls) * hlog 2 / q3 ≤ q4) => have q92 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q91 (@Cash.Proof.negLE _ _ _ q4 q1) :); have q103 := (fun (q78 : Cash.L.D q79 6) =>
                        Cash.L.OrderBox.conflict _ _ _ _ _ _ q80 q94 q96 (Cash.Proof.left1 _ _ _ _ _ q98 q100) _ 5 1 _ q78 (Cash.L.packD _ _ q20) (Cash.L.packD _ _ q92) (@Cash.L.topD (Hy ℝ) q7 q101) (@Eq.refl Bool true) :);
                        have q105 := (fun (q23 : Cash.L.D q24 6) => Cash.L.Product.conflict _ _ _ q28 _ _ _ q23 (Cash.L.refute _ _ q77) (Cash.L.refute _ _ q103) rfl :); have q108 := (fun (q21 : Cash.L.D q22 4) =>
                        Cash.L.Product.conflict _ _ _ q85 _ _ _ q21 q106 (Cash.L.refute _ _ q105) (@Eq.refl Bool true) :); have q115 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q108) (Cash.L.refute _ _ q114) :); have q117 := (fun
                        (q18 : Cash.L.D q19 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _ (@Cash.Proof.preR _ _ q4 _ _ _ 1 (@Cash.Proof.epsR _ _ _)) rfl) _ 5 _ q18 (Cash.L.packD _ _ q20) q115 rfl :);
                        have q120 := (fun (q118 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) 6) => Cash.L.Product.conflict _ _ _ q85 _ _ _ q115 q118 (Cash.L.refute _ _ q105) rfl :); have q122 := (fun (q15 : Cash.L.D q11 6) =>
                        Cash.L.Product.conflict _ _ _ q17 _ _ _ (Cash.L.refute _ _ q117) (Cash.L.refute _ _ q120) q15 rfl :); have q131 := (fun (q5 : Cash.L.D (Cash.Proof.node q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                        (hlog q3) 1 Cash.Proof.eps))) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q14 (@Cash.L.linkGiven _ _ _ q3 _ _ (@Cash.Proof.normAtom _ _ q3) (@Cash.Proof.normAtom _ _ _)) (@Cash.Proof.left1 _ _ q11 _ _ _ q11
                        (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ q11)) (@Cash.Proof.left1 _ _ q13 _ _ _ q13 (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ q13)) _ _ 6 _ (Cash.L.refute _ _ q122) (@Cash.L.topD _ _ _)
                        (Cash.L.negD _ _ 5 q129 (Cash.L.packD _ _ q127)) q5 rfl :); have q134 := (@Cash.L.unpackD (Hy ℝ) q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) q67) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q133
                        (Cash.L.refute _ _ q131)) :); have q147 := (@Cash.L.weaken (Hy ℝ) _ q11 1 3 rfl (Cash.L.refute _ _ q122) :); have q148 := (fun (q135 : Cash.L.D q138 3) => Cash.L.orClash _ _ _ _ q146 q147 q135 :);
                        have q149 := (@Cash.L.unpackD (Hy ℝ) q7 q138 Cash.Proof.Kind.eq (Cash.L.refute _ _ q148) :); have q174 := (@Cash.L.weaken (Hy ℝ) _ q79 1 3 rfl (Cash.L.refute _ _ q103) :); have q180 := (fun
                        (q165 : Cash.L.D q167 3) => Cash.L.orClash _ _ _ _ q173 q174 (Cash.L.negD _ _ _ q178 q165) :); have q181 := (@Cash.L.unpackD (Hy ℝ) q7 q167 Cash.Proof.Kind.eq (Cash.L.refute _ _ q180) :); have q191 := (@Cash.L.weaken
                        (Hy ℝ) _ q24 1 3 rfl (Cash.L.refute _ _ q105) :); have q197 := (fun (q182 : Cash.L.D q184 3) => Cash.L.orClash _ _ _ _ q190 q191 (Cash.L.negD _ _ _ q195 q182) :); have q198 := (@Cash.L.unpackD
                        (Hy ℝ) q7 q184 Cash.Proof.Kind.eq (Cash.L.refute _ _ q197) :); have q199 := (Cash.Proof.hadd _ _ _ _ _ q181 q198 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ q158 _ _ _ _ (@Cash.Proof.aj _ _ _ _)
                        (@Cash.Proof.aj _ _ q158 _)) (@Cash.Proof.right1 _ _ _ _ _ _ _ q175 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _)) :); have q200 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _
                        (Cash.Proof.heqMul _ _ _ q159 q164) q199 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 _ _ q158 _ _ _ _ q156 (@Cash.Proof.azl _ _ _)) (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ _ _)) :);
                        have q207 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q149 q200 q206 :); have q216 := (fun (q208 : Cash.L.D q209 3) => Cash.L.orClash _ _ _ _ q210 (@Cash.L.weaken (Hy ℝ) _ q22 1 3 rfl q115)
                        (Cash.L.negD _ _ _ q214 q208) :); have q217 := (@Cash.L.unpackD (Hy ℝ) q7 q209 Cash.Proof.Kind.eq (Cash.L.refute _ _ q216) :); have q221 := (fun (q219 : Cash.L.D q93 6) => Cash.L.Product.conflict _ _ _ q82 _ _ _
                        (Cash.L.refute _ _ q117) q219 q115 rfl :); have q223 := (fun (q218 : Cash.L.D q101 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q80 q94 q96 (Cash.Proof.left1 _ _ _ _ _ q98 q100) _ _ 1 _ (@Cash.L.topD (Hy ℝ) q7 q79)
                        (Cash.L.refute _ _ q221) (Cash.L.packD _ _ q92) q218 rfl :); have q224 := (@Cash.L.unpackD (Hy ℝ) q7 q101 Cash.Proof.Kind.gt (Cash.L.refute _ _ q223) :); have q225 := (Cash.Proof.hadd _ _ _ _ _ q217 q224
                        (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.left1 _ _ _ _ _ _ _ q212 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _)) :);
                        have q226 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q207 q225 (@Cash.Proof.both _ _ _ _ _ _ q13 _ _ (@Cash.Proof.left1 _ _ q13 _ _ _ q13 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q142 q176
                        (@Cash.Proof.azl (Hy ℝ) q7 Cash.Proof.z)) (@Cash.Proof.azr (Hy ℝ) q7 q13)) (@Cash.Proof.left0 _ _ _ _ _ _ _ q193 (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ q13 _)) :);
                        have q227 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q134 q226 (@Cash.Proof.both _ _ _ q67 q13 _ _ _ _ (@Cash.Proof.cLeaf _ _ q12 _ _ (@Eq.refl Bool true)) q150 (@Cash.Proof.azl (Hy ℝ) q7 Cash.Proof.z)) :);
                        (Cash.Proof.hfalse q227 :)
                      exact Classical.byContradiction q228))

theorem width : 1 ≤ W ∧ W ≤ Drum.G := by (set_option backward.isDefEq.respectTransparency false in
                                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                          let q5 := Tropic.Step.one q4
                                          have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                          let q8 := Q 500000000
                                          let q9 := Q 510000000
                                          let q10 := Tropic.Op.sub q4 W (hnatCast Drum.G)
                                          let q11 := Tropic.Op.sub q4 q5 W
                                          have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          let q13 : (Tropic.Basis q4) := { base := 27, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q9) (Tropic.fork q4 2 (fun h =>
                                                                             Tropic.Step.cost q4 q8) fun h => q8)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q10) fun h => hnatCast Drum.G) (Tropic.fork q4 6 (fun h => W) (Tropic.fork q4 7
                                                                             (fun h => Tropic.Op.sub q4 W (hnatCast rolls)) fun h => hnatCast rolls)))) (Tropic.fork q4 12 (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4
                                            (hnatCast Drum.G) (Ej 55)) fun h => Ej 55) (Tropic.fork q4 11 (fun h => Tropic.Op.sub q4 (hnatCast rolls) q8) fun h => Tropic.Op.sub q4 (Ej 0) (Ej 55))) (Tropic.fork q4 14 (Tropic.fork q4 13
                                            (fun h => Ej 0) fun h => Tropic.Op.sub q4 (Ej 0) q9) (Tropic.fork q4 15 (fun h => q11) (Tropic.fork q4 16 (fun h => hnatCast rolls / 2) fun h => Tropic.Op.sub q4 (hnatCast rolls / 2) W)))) }
                                          have q14 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q13 0 q5 27 rfl rfl)
                                          have q15 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q13 2 _ 27 rfl rfl) (Tropic.Mag.rootMark q4 q8)
                                          have q16 := Tropic.Mag.ofUnit q4 q13 q8 (Tropic.Pack.spot (Nat.pow 27 0)) q14
                                          have q19 := fun (q17 : Tropic.Good q4 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q4 true true q8) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q8) (@And.left _ _ (@Q_large _))
                                            (Tropic.Step.of_zero q4 q8 true q17)
                                          let q20 := Tropic.Step.two q4
                                          have q21 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q4 q13 3 q8 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 2 _ 27 rfl rfl) (Tropic.Step.cost_lb q4 q8) q19 (Tropic.Mag.twoMark q4 q8)
                                          have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 7 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 8 _ 27 rfl rfl) _ _
                                            (@Tropic.spot_intro q4 q13 6 _ 27 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 9 _ 27 rfl rfl) _ _
                                            (@Tropic.spot_intro q4 q13 10 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 5 _ 27 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                          have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 q10 _ (@Tropic.spot_intro q4 q13 4 q10 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 5 _ 27 rfl rfl) _ _
                                            (@Tropic.spot_intro q4 q13 6 _ 27 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ q23
                                          have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 12 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 10 _ 27 rfl rfl) _ _
                                            (@Tropic.spot_intro q4 q13 13 _ 27 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 14 _ 27 rfl rfl) q9 _
                                            (Tropic.spot_intro q4 q13 1 q9 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 13 _ 27 rfl rfl) (@Tropic.Op.subRow q4 _ q9)))
                                          have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 11 _ 27 rfl rfl) q8 _ (Tropic.spot_intro q4 q13 3 q8 27 rfl rfl) _ _
                                            (@Tropic.spot_intro q4 q13 8 _ 27 rfl rfl) (@Tropic.Op.subRow q4 _ q8)) _ q25
                                          have q27 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q26)
                                          have q31 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 q11 _ (@Tropic.spot_intro q4 q13 15 q11 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 6 _ 27 rfl rfl) q5 _
                                            (Tropic.spot_intro q4 q13 0 q5 27 rfl rfl) (@Tropic.Op.subRow q4 q5 _))) 2
                                          have q32 := Tropic.spot_intro q4 q13 16 (hnatCast rolls / 2) 27 rfl rfl
                                          have q33 := Tropic.spot_intro q4 q13 8 (hnatCast rolls) 27 rfl rfl
                                          have q34 := Tropic.Op.flipMul q4 (hnatCast rolls) (Tropic.Op.inv q4 2) (hnatCast rolls / 2) (Tropic.Op.divRow q4 (hnatCast rolls) 2)
                                          have q35 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q4 2)
                                          have q36 := Tropic.Lin.rscale _ _ _ _ q32 _ _ q33 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q34 q35)
                                          have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q4 q13 _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 17 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q4 q13 6 _ 27 rfl rfl) _ _ q32
                                            (@Tropic.Op.subRow q4 _ _)) 2) _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 _ _ (@Tropic.spot_intro q4 q13 11 _ 27 rfl rfl) q8 _ (Tropic.spot_intro q4 q13 3 q8 27 rfl rfl) _ _ q33
                                            (@Tropic.Op.subRow q4 _ q8)))
                                          have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q31 _ q36) _ q37
                                          have q39 := @Iff.mp _ (¬Tropic.Cmp q4 q20 q8 q5) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                          have q40 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q13 0 q5 27 rfl rfl) q39
                                          have q41 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q40 2
                                          have q42 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q38) _ q41
                                          have q45 := Tropic.spot_intro q4 q13 17 (Tropic.Op.sub q4 (hnatCast rolls / 2) W) 27 rfl rfl
                                          have q46 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (hnatCast rolls / 2) W)) (Tropic.Op.leSub q4 (hnatCast rolls / 2) W) (@And.left _ _ offset)
                                          have q47 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q45 q46) 2
                                          have q48 := Tropic.spot_intro q4 q13 11 (Tropic.Op.sub q4 (hnatCast rolls) q8) 27 rfl rfl
                                          have q49 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q8) (@QN_cast _))
                                          have q50 := Tropic.Lin.plus _ _ _ _ _ q47 (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q48 q49)
                                          have q53 := fun (q30 : Tropic.Good q4 true false q11) => have q43 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q13 15 q11 27 rfl rfl) q30 :); have q44 := (Tropic.Lin.times _ _ _ _
                                            (Tropic.Pack.spot (Nat.pow 27 15)) q43 2 :); have q51 := (Tropic.Lin.plus _ _ _ _ _ q42 _ (Tropic.Lin.plus _ _ _ _ _ q44 _ q50) :);
                                            (Tropic.Lin.finish q4 q13 true q8 true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q4 q13 3 q8 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 27 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 16)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 8)) 1)))) (Tropic.Pack.plus
                                               (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 17)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16)))) 2)
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))))
                                               (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 15)) 2) (Tropic.Pack.plus (Tropic.Pack.times
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))) 2) (Tropic.Pack.spot (Nat.pow 27 11))))) q51 0 (@Tropic.checked q4 q13 _ 27 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4
                                            (Tropic.Step.zero q4) q8) (@And.left _ _ (@Q_large _))) :)
                                          have q54 := @Iff.mpr (1 ≤ W) (Tropic.Good q4 true true q11) (Tropic.Op.leSub q4 q5 W) (Tropic.Step.sign_cover _ _ q53)
                                          have q61 := Tropic.spot_intro q4 q13 9 (Tropic.Op.sub q4 (hnatCast Drum.G) (Ej 55)) 27 rfl rfl
                                          have q62 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (hnatCast Drum.G) (Ej 55))) (Tropic.Op.eqSub q4 (hnatCast Drum.G) (Ej 55)) (EjN_cast 55)
                                          have q63 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q61 (Tropic.Step.of_zero _ _ false q62)
                                          have q64 := Tropic.spot_intro q4 q13 7 (Tropic.Op.sub q4 W (hnatCast rolls)) 27 rfl rfl
                                          have q65 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 W (hnatCast rolls))) (Tropic.Op.leSub q4 W (hnatCast rolls)) (@And.right _ _ offset)
                                          have q66 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q64 q65) (Tropic.Pack.spot (Nat.pow 27 9)) q63
                                          have q68 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q8) (@QN_cast _))
                                          have q70 := Tropic.spot_intro q4 q13 12 (Tropic.Op.sub q4 (Ej 0) (Ej 55)) 27 rfl rfl
                                          have q71 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) (Ej 55))) (Tropic.Op.leSub q4 (Ej 0) (Ej 55)) (@And.left _ _ (@Ej_trigger _))
                                          have q72 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q9)) (Tropic.Op.eqSub q4 (Ej 0) q9) (And.left (And.right (Ej_trigger 0)))
                                          have q73 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q4 q13 14 _ 27 rfl rfl) (Tropic.Step.of_zero _ _ false q72)
                                          have q74 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q70 q71) (Tropic.Pack.spot (Nat.pow 27 14)) q73
                                          have q78 := @Nat.le_of_ble_eq_true (Nat.succ 500000000) 510000000 rfl
                                          have q79 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q9 q5) (@Iff.refl _) (Q_gap q78)
                                          have q82 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))))) 27 rfl rfl
                                          have q84 := fun (q1 : ¬(1 ≤ W ∧ W ≤ hnatCast Drum.G)) => have q56 := (fun (q29 : ¬Tropic.Good q4 true false q10) => have q55 := (And.intro q54 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _)
                                            (@Tropic.Step.sign_cover q4 q10 q29)) :); (q1 q55 :) :); have q58 := (fun (q28 : Tropic.Promo q4 false q9 q10) => Tropic.Step.promo_sign _ _ _ _ q28 (Classical.byContradiction q56) :);
                                            have q59 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q13 4 q10 27 rfl rfl) q58 :); have q60 := (Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.spot (Nat.pow 27 4)) q59 :);
                                            have q77 := (fun (q22 : ¬Tropic.Cmp q4 q20 q9 q8) => have q67 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q13 3 q8 27 rfl rfl) q22 :); have q69 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) q67 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q48 q68) :); have q75 := (Tropic.Lin.plus _ _ _ _ _
                                            (Tropic.Lin.plus _ _ _ _ _ q60 _ q66) _ (Tropic.Lin.plus _ _ _ _ _ q69 _ q74) :); (Tropic.Lin.finish q4 q13 true q9 true (Tropic.Pack.spot (Nat.pow 27 1))
                                            (Tropic.spot_intro q4 q13 1 q9 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9))
                                            (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11))
                                            (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot
                                            (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 1)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13)))))))) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.spot
                                            (Nat.pow 27 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))) (Tropic.Pack.plus
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.spot (Nat.pow 27 14))))) q75 0 (@Tropic.checked q4 q13 _ 27 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q9) (@And.left _ _
                                            (@Q_large _))) :) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 q9 27 rfl rfl) _ _ (Tropic.spot_intro q4 q13 3 q8 27 rfl rfl) (Classical.byContradiction q77)
                                            (Tropic.Step.cmp_z _ _ _ _ q79) (Tropic.Mag.twoMark q4 q8) :); have q81 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q16 _ q15) _ (Tropic.Mag.plus _ _ _ _ q21 _ q80) :);
                                            have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 q5 27 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q9 27 rfl rfl) q79 q7 _ q81 q82 :); (Tropic.Mag.finish _ _ q83 :)
                                          exact Classical.byContradiction q84)

abbrev bell := Ej 20
abbrev env := Geo.env bell

abbrev d := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℕ) (fun ρ => (Geo.envelope (delta% (delta% ρ.1).2) (delta% ρ.2)).d) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fixed ℝ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty N0) (Ej 20)) (fixed ℕ) (by
                (set_option backward.isDefEq.respectTransparency false in
                 have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 N0 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q2
                   (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 (Ej 20) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Ej 20) _ q4 q6 q5 :);
                   have q8 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => (Geo.envelope ρ.1.2 ρ.2).d) _ (fixed ℕ) _ q7 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _
                   (@Transfer.tr_std q1 Type ℝ) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
                 exact Transfer.doneClose _ _ q13))
abbrev s := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℝ) (fun ρ => (Geo.envelope (delta% (delta% ρ.1).2) (delta% ρ.2)).s) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fixed ℝ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty N0) (Ej 20)) (fixed ℝ) (by
                (set_option backward.isDefEq.respectTransparency false in
                 have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 N0 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q2
                   (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 (Ej 20) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Ej 20) _ q4 q6 q5 :);
                   have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (Geo.envelope ρ.1.2 ρ.2).s) _ (fixed ℝ) _ q7 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _
                   (@Transfer.tr_std q1 Type ℝ) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
                 exact Transfer.doneClose _ _ q13))
abbrev z := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℝ) (fun ρ => (Geo.envelope (delta% (delta% ρ.1).2) (delta% ρ.2)).zmin) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fixed ℝ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty N0) (Ej 20)) (fixed ℝ) (by
                (set_option backward.isDefEq.respectTransparency false in
                 have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 N0 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q2
                   (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 (Ej 20) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Ej 20) _ q4 q6 q5 :);
                   have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (Geo.envelope ρ.1.2 ρ.2).zmin) _ (fixed ℝ) _ q7 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _
                   (@Transfer.tr_std q1 Type ℝ) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
                 exact Transfer.doneClose _ _ q13))
abbrev M := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℝ) (fun ρ => (Geo.envelope (delta% (delta% ρ.1).2) (delta% ρ.2)).M) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fixed ℝ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty N0) (Ej 20)) (fixed ℝ) (by
                (set_option backward.isDefEq.respectTransparency false in
                 have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 N0 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q2
                   (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 (Ej 20) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Ej 20) _ q4 q6 q5 :);
                   have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (Geo.envelope ρ.1.2 ρ.2).M) _ (fixed ℝ) _ q7 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _
                   (@Transfer.tr_std q1 Type ℝ) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
                 exact Transfer.doneClose _ _ q13))
abbrev eps := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℝ) (fun ρ => (Geo.envelope (delta% (delta% ρ.1).2) (delta% ρ.2)).eps) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fixed ℝ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty N0) (Ej 20)) (fixed ℝ) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 N0 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 (Ej 20) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Ej 20) _ q4 q6 q5 :);
                     have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (Geo.envelope ρ.1.2 ρ.2).eps) _ (fixed ℝ) _ q7 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _
                     (@Transfer.tr_std q1 Type ℝ) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q11 :)
                   exact Transfer.doneClose _ _ q13))

theorem dtr : (d : ℝˢ) = Geo.ballast := congrArg hnatCast (Geo.env_ballast bell)

theorem str : 0 < s ∧ hlog s = - (N0 : ℝˢ)^40 := by
  unfold s
  rw [Geo.env_s (Ej 20)]
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      have q2 := Cash.L.HRules.exp ((-hnatCast N0 ^ 40 : (Obj.El (fixed ℝ))) :)
                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q4 : (Cash.Proof.Setup (Obj.El (fixed ℝ))) := { f := instFieldHy, o := instLinearOrderHy, h := q3 }
                      have q5 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _))
                        (@Cash.Proof.azr _ _ _)) (And.left q2)
                      have q6 := @Cash.Proof.normAtom (Obj.El (fixed ℝ)) q4 (hexp (-hnatCast N0 ^ 40) :)
                      have q7 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q4 (Cash.Proof.pre (hexp (-hnatCast N0 ^ 40)) 1 Cash.Proof.eps :) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q8 := @Cash.Proof.azl (Obj.El (fixed ℝ)) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hexp (-hnatCast N0 ^ 40)) 1 Cash.Proof.eps) :)
                      have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El (fixed ℝ)) q4) (Cash.Proof.normNeg _ _ _ q6 q7) q8
                      have q11 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q4 (Cash.Proof.pre (hexp (-hnatCast N0 ^ 40)) 1 Cash.Proof.eps :) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q13 := fun (q1 : (¬0 < hexp (-hnatCast N0 ^ 40) :)) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (Cash.Proof.negLT _ _ _ q1) :); have q12 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q5)
                        (Cash.L.negD _ _ 5 q11 (Cash.L.packD _ _ q10)) :); (Cash.L.botD _ q12 :)
                      exact Classical.byContradiction q13)
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 : (Hy ℝ) := hnatCast N0
                      let q3 := -q2 ^ 40
                      let q4 := hlog (hexp q3)
                      have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q7 : (Cash.Proof.Setup (Obj.El (fixed ℝ))) := { f := instFieldHy, o := instLinearOrderHy, h := q6 }
                      have q8 := @Cash.Proof.epsL (Obj.El (fixed ℝ)) q7 Cash.Proof.eps
                      have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q2 _ _ _ 1 1 q8) rfl
                      have q10 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ q2 _ (@Cash.Proof.normAtom _ _ q2)) q9
                      have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q2 _ _ _ 2 2 q8) rfl
                      have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q2 _ _ _ 4 1 q8) rfl
                      have q13 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q10 q11) (@Cash.Proof.normAtom (Obj.El (fixed ℝ)) q7 q2) q12
                      have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q2 _ _ _ 5 5 q8) rfl
                      have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q2 _ _ _ 10 10 q8) rfl
                      have q16 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q13 q14) q15
                      have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q2 _ _ _ 20 20 q8) rfl
                      have q18 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q7 (Cash.Proof.pre q2 40 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q19 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q16 q17) q18
                      have q20 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q7 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El (fixed ℝ)) q7 q4) q20
                      have q22 := @Cash.Proof.aj (Obj.El (fixed ℝ)) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 40 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))
                      have q24 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q3) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q19 q21 q22) q5
                      have q26 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q7 (Cash.Proof.pre q2 40 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q27 := @Cash.Proof.ajs (Obj.El (fixed ℝ)) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 40 Cash.Proof.eps))
                      have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El (fixed ℝ)) q7 q4) (Cash.Proof.normNeg _ _ _ q19 q26) q27
                      have q29 := fun (q25 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q4) => Cash.Proof.certify _ _ _ _ q28 q25
                      have q30 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q19 q21 q22) (And.right (Cash.L.HRules.exp q3))
                      have q31 := @Cash.Proof.azl (Obj.El (fixed ℝ)) q7 Cash.Proof.z
                      have q32 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q7 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q33 := Cash.L.negD _ _ 4 (Cash.Proof.both _ _ _ _ _ _ _ q26 q32 q31) (Cash.L.packD _ _ q30)
                      have q34 := Cash.L.negD _ _ _ (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q18 q20 (@Cash.Proof.azl _ _ _)) (Cash.L.weaken _ 4 5 rfl q33)
                      have q36 := fun (q1 : ¬q4 = q3) => Cash.L.orClash _ _ _ _ (Or.imp q24 q29 (Cash.Proof.neCases _ _ _ q1)) q34 (@Cash.L.weaken _ _ _ 4 6 rfl q33)
                      exact Classical.byContradiction q36))

theorem ztr : 0 < z ∧ hlog z = bell := by
  unfold z
  unfold bell
  rw [Geo.env_zmin (Ej 20)]
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q3 : (Cash.Proof.Setup (Obj.El (fixed ℝ))) := { f := instFieldHy, o := instLinearOrderHy, h := q2 }
                      have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _))
                        (@Cash.Proof.azr _ _ _)) (And.left (Cash.L.HRules.exp (Ej 20)))
                      have q5 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre (hexp (Ej 20)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q6 := @Cash.Proof.normAtom (Obj.El (fixed ℝ)) q3 (hexp (Ej 20))
                      have q7 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre (hexp (Ej 20)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q8 := @Cash.Proof.azl (Obj.El (fixed ℝ)) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hexp (Ej 20)) 1 Cash.Proof.eps))
                      have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El (fixed ℝ)) q3) (Cash.Proof.normNeg _ _ _ q6 q7) q8
                      have q12 := fun (q1 : ¬0 < hexp (Ej 20)) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (Cash.Proof.negLT _ _ _ q1) :); have q11 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q4) (Cash.L.negD _ _ 5 q5
                        (Cash.L.packD _ _ q10)) :); (Cash.L.botD _ q11 :)
                      exact Classical.byContradiction q12)
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 := Ej 20
                      let q3 := hlog (hexp q2)
                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q6 : (Cash.Proof.Setup (Obj.El (fixed ℝ))) := { f := instFieldHy, o := instLinearOrderHy, h := q5 }
                      have q7 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q6 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El (fixed ℝ)) q6 q3) q7
                      have q9 := @Cash.Proof.aj (Obj.El (fixed ℝ)) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                      have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El (fixed ℝ)) q6 q2) q8 q9
                      have q11 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => @Cash.Proof.certify _ q6 _ _ _ _ q10 q4
                      have q13 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q6 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El (fixed ℝ)) q6 q2) q13
                      have q15 := @Cash.Proof.ajs (Obj.El (fixed ℝ)) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                      have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El (fixed ℝ)) q6 q3) q14 q15
                      have q17 := fun (q12 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ q16 q12
                      have q18 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q10 (And.right (Cash.L.HRules.exp q2))
                      have q20 := fun (q1 : ¬q3 = q2) => Cash.L.orClash _ _ _ _ (Or.imp q11 q17 (Cash.Proof.neCases _ _ _ q1)) (Cash.L.weaken _ 4 6 rfl (Cash.L.packD _ _ q18)) (@Cash.L.negD _ _ _ _ 5 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q13
                        (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _)) (@Cash.L.weaken _ _ _ 4 5 rfl (Cash.L.packD _ _ q18)))
                      exact Classical.byContradiction q20))

theorem Mtr : 0 < M ∧ hlog M = bell^20 := by
  unfold M
  unfold bell
  rw [Geo.env_M (Ej 20)]
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q3 : (Cash.Proof.Setup (Obj.El (fixed ℝ))) := { f := instFieldHy, o := instLinearOrderHy, h := q2 }
                      have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _))
                        (@Cash.Proof.azr _ _ _)) (And.left (Cash.L.HRules.exp (Ej 20 ^ 20 :)))
                      have q5 := @Cash.Proof.normAtom (Obj.El (fixed ℝ)) q3 (hexp (Ej 20 ^ 20) :)
                      have q6 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre (hexp (Ej 20 ^ 20)) 1 Cash.Proof.eps :) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q7 := @Cash.Proof.azl (Obj.El (fixed ℝ)) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hexp (Ej 20 ^ 20)) 1 Cash.Proof.eps) :)
                      have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El (fixed ℝ)) q3) (Cash.Proof.normNeg _ _ _ q5 q6) q7
                      have q10 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre (hexp (Ej 20 ^ 20)) 1 Cash.Proof.eps :) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q12 := fun (q1 : (¬0 < hexp (Ej 20 ^ 20) :)) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (Cash.Proof.negLT _ _ _ q1) :); have q11 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q4)
                        (Cash.L.negD _ _ 5 q10 (Cash.L.packD _ _ q9)) :); (Cash.L.botD _ q11 :)
                      exact Classical.byContradiction q12)
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 := Ej 20
                      let q3 := q2 ^ 20
                      let q4 := hlog (hexp q3)
                      have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q7 : (Cash.Proof.Setup (Obj.El (fixed ℝ))) := { f := instFieldHy, o := instLinearOrderHy, h := q6 }
                      have q8 := @Cash.Proof.epsL (Obj.El (fixed ℝ)) q7 Cash.Proof.eps
                      have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q2 _ _ _ 1 1 q8) rfl
                      have q10 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ q2 _ (@Cash.Proof.normAtom _ _ q2)) q9
                      have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q2 _ _ _ 2 2 q8) rfl
                      have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q2 _ _ _ 4 1 q8) rfl
                      have q13 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q10 q11) (@Cash.Proof.normAtom (Obj.El (fixed ℝ)) q7 q2) q12
                      have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q2 _ _ _ 5 5 q8) rfl
                      have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q2 _ _ _ 10 10 q8) rfl
                      have q16 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q13 q14) q15
                      have q17 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q7 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El (fixed ℝ)) q7 q4) q17
                      have q19 := @Cash.Proof.aj (Obj.El (fixed ℝ)) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 20 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))
                      have q21 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q3) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q16 q18 q19) q5
                      have q23 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q7 (Cash.Proof.pre q2 20 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q24 := @Cash.Proof.ajs (Obj.El (fixed ℝ)) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 20 Cash.Proof.eps))
                      have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El (fixed ℝ)) q7 q4) (Cash.Proof.normNeg _ _ _ q16 q23) q24
                      have q26 := fun (q22 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q4) => Cash.Proof.certify _ _ _ _ q25 q22
                      have q27 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q16 q18 q19) (And.right (Cash.L.HRules.exp q3))
                      have q29 := fun (q1 : ¬q4 = q3) => Cash.L.orClash _ _ _ _ (Or.imp q21 q26 (Cash.Proof.neCases _ _ _ q1)) (Cash.L.weaken _ 4 6 rfl (Cash.L.packD _ _ q27)) (@Cash.L.negD _ _ _ _ 5 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q23
                        (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _)) (@Cash.L.weaken _ _ _ 4 5 rfl (Cash.L.packD _ _ q27)))
                      exact Classical.byContradiction q29))

theorem epstr : 0 < eps ∧ hlog eps = -bell^30 := by
  unfold eps
  unfold bell
  rw [Geo.env_eps (Ej 20)]
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q3 : (Cash.Proof.Setup (Obj.El (fixed ℝ))) := { f := instFieldHy, o := instLinearOrderHy, h := q2 }
                      have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _))
                        (@Cash.Proof.azr _ _ _)) (And.left (Cash.L.HRules.exp (-Ej 20 ^ 30 :)))
                      have q5 := @Cash.Proof.normAtom (Obj.El (fixed ℝ)) q3 (hexp (-Ej 20 ^ 30) :)
                      have q6 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre (hexp (-Ej 20 ^ 30)) 1 Cash.Proof.eps :) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q7 := @Cash.Proof.azl (Obj.El (fixed ℝ)) q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hexp (-Ej 20 ^ 30)) 1 Cash.Proof.eps) :)
                      have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El (fixed ℝ)) q3) (Cash.Proof.normNeg _ _ _ q5 q6) q7
                      have q10 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre (hexp (-Ej 20 ^ 30)) 1 Cash.Proof.eps :) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q12 := fun (q1 : (¬0 < hexp (-Ej 20 ^ 30) :)) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (Cash.Proof.negLT _ _ _ q1) :); have q11 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q4)
                        (Cash.L.negD _ _ 5 q10 (Cash.L.packD _ _ q9)) :); (Cash.L.botD _ q11 :)
                      exact Classical.byContradiction q12)
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 := Ej 20
                      let q3 := -q2 ^ 30
                      let q4 := hlog (hexp q3)
                      have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q7 : (Cash.Proof.Setup (Obj.El (fixed ℝ))) := { f := instFieldHy, o := instLinearOrderHy, h := q6 }
                      have q8 := @Cash.Proof.epsL (Obj.El (fixed ℝ)) q7 Cash.Proof.eps
                      have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q2 _ _ _ 1 1 q8) rfl
                      have q10 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ q2 _ (@Cash.Proof.normAtom _ _ q2)) q9
                      have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q2 _ _ _ 2 1 q8) rfl
                      have q12 := Cash.Proof.powSucc _ _ _ _ _ q10 (@Cash.Proof.normAtom (Obj.El (fixed ℝ)) q7 q2) q11
                      have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q2 _ _ _ 3 3 q8) rfl
                      have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q2 _ _ _ 6 1 q8) rfl
                      have q15 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q12 q13) (@Cash.Proof.normAtom (Obj.El (fixed ℝ)) q7 q2) q14
                      have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q2 _ _ _ 7 7 q8) rfl
                      have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q2 _ _ _ 14 1 q8) rfl
                      have q18 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q15 q16) (@Cash.Proof.normAtom (Obj.El (fixed ℝ)) q7 q2) q17
                      have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q2 _ _ _ 15 15 q8) rfl
                      have q20 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q7 (Cash.Proof.pre q2 30 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q21 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q18 q19) q20
                      have q22 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q7 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El (fixed ℝ)) q7 q4) q22
                      have q24 := @Cash.Proof.aj (Obj.El (fixed ℝ)) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 30 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))
                      have q26 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q3) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q21 q23 q24) q5
                      have q28 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q7 (Cash.Proof.pre q2 30 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q29 := @Cash.Proof.ajs (Obj.El (fixed ℝ)) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 30 Cash.Proof.eps))
                      have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El (fixed ℝ)) q7 q4) (Cash.Proof.normNeg _ _ _ q21 q28) q29
                      have q31 := fun (q27 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q4) => Cash.Proof.certify _ _ _ _ q30 q27
                      have q32 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q21 q23 q24) (And.right (Cash.L.HRules.exp q3))
                      have q33 := @Cash.Proof.azl (Obj.El (fixed ℝ)) q7 Cash.Proof.z
                      have q34 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q7 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q35 := Cash.L.negD _ _ 4 (Cash.Proof.both _ _ _ _ _ _ _ q28 q34 q33) (Cash.L.packD _ _ q32)
                      have q36 := Cash.L.negD _ _ _ (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q20 q22 (@Cash.Proof.azl _ _ _)) (Cash.L.weaken _ 4 5 rfl q35)
                      have q38 := fun (q1 : ¬q4 = q3) => Cash.L.orClash _ _ _ _ (Or.imp q26 q31 (Cash.Proof.neCases _ _ _ q1)) q36 (@Cash.L.weaken _ _ _ 4 6 rfl q35)
                      exact Classical.byContradiction q38))

theorem H_s : Drum.H^10000 ≤ s⁻¹ := by
  have : s⁻¹ = hexp ((N0 : ℝˢ)^40) := by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 := fixed ℝ
                                          let q3 := s⁻¹
                                          let q4 : (Hy ℝ) := hnatCast N0
                                          let q5 := hexp (q4 ^ 40)
                                          have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q7 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q6 }
                                          have q8 := Cash.Proof.preB q4 _ _ _ 1 1 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
                                          have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                                          have q10 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ q4 _ (@Cash.Proof.normAtom _ _ q4)) q9
                                          have q11 := Cash.Proof.preB q4 _ _ _ 2 2 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
                                          have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                                          have q13 := Cash.Proof.preB q4 _ _ _ 4 1 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
                                          have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
                                          have q15 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q10 q12) (@Cash.Proof.normAtom (Obj.El q2) q7 q4) q14
                                          have q16 := Cash.Proof.preB q4 _ _ _ 5 5 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
                                          have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                          have q18 := Cash.Proof.preB q4 _ _ _ 10 10 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
                                          have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
                                          have q20 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q15 q17) q19
                                          have q21 := Cash.Proof.preB q4 _ _ _ 20 20 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
                                          have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
                                          have q23 := @Cash.Proof.cLeaf (Obj.El q2) q7 (Cash.Proof.pre q4 40 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q24 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q20 q22) q23
                                          let q25 := Cash.Proof.pre (hlog s) 1 Cash.Proof.eps
                                          have q26 := @Cash.Proof.cLeaf (Obj.El q2) q7 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 (hlog s)) q26
                                          have q28 := Cash.Proof.normSub _ _ _ _ _ q24 q27 (@Cash.Proof.aj _ _ _ _)
                                          have q29 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q28 (And.right str)
                                          have q30 := @Cash.Proof.cLeaf (Obj.El q2) q7 (Cash.Proof.pre q4 40 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q31 := @Cash.Proof.cLeaf (Obj.El q2) q7 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q32 := Cash.Proof.both _ _ _ _ _ _ _ q30 q31 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                                          have q33 := @Cash.L.unpackD (Obj.El q2) q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 40 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q25)) Cash.Proof.Kind.eq
                                            (Cash.L.negD _ _ 4 q32 (Cash.L.packD _ _ q29))
                                          have q34 := @Cash.Proof.epsR (Obj.El q2) q7 (Cash.Proof.pre q4 40 Cash.Proof.eps)
                                          have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q34 rfl
                                          have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q25) rfl
                                          have q37 := Cash.Proof.mulL _ _ _ _ _ _ q35 q36 (@Cash.Proof.aj _ _ _ _)
                                          have q38 := @Cash.Proof.cLeaf (Obj.El q2) q7 (Cash.Proof.pre (hlog q3) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 (hlog q3)) q38
                                          have q40 := @Cash.Proof.ajs (Obj.El q2) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q25) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog q3) 1 Cash.Proof.eps))
                                          have q41 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q27 q39 q40) (And.right (And.right (Cash.L.HRules.inv s)))
                                          have q42 := @Cash.Proof.cLeaf (Obj.El q2) q7 (Cash.Proof.pre (hlog q3) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q43 := Cash.Proof.both _ _ _ _ _ _ _ q42 q31 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                                          have q44 := @Cash.L.unpackD (Obj.El q2) q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (hlog q3) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q25)) Cash.Proof.Kind.eq
                                            (Cash.L.negD _ _ 4 q43 (Cash.L.packD _ _ q41))
                                          have q45 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q33 q37) q44 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) q31 (@Cash.Proof.azr _ _ _))
                                          have q46 := @Cash.Proof.cLeaf (Obj.El q2) q7 (Cash.Proof.pre (hlog q5) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 (hlog q5)) q46
                                          have q48 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 40 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog q5) 1 Cash.Proof.eps))
                                          have q49 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q20 q22) q47 q48
                                          have q50 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q49 (And.right (Cash.L.HRules.exp (q4 ^ 40 :)))
                                          have q51 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q45 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q50)) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.left0 _ _ _ _ _ _ _ q30 (@Cash.Proof.azl _ _ _))
                                            (@Cash.Proof.aj _ _ _ _))
                                          have q53 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ q5 _ _ _ _ (@Cash.Proof.normAtom _ _ q5) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl
                                            (Obj.El q2) q7 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (And.left (Cash.L.HRules.exp (q4 ^ 40 :)))
                                          let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)
                                          have q56 := And.right (@Cash.Rules.inv_rule (Obj.El q2) q7 s)
                                          have q58 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 s) (@Cash.Proof.normAtom (Obj.El q2) q7 s) (@Cash.Proof.normAtom (Obj.El q2) q7 q3)
                                          have q59 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q7) (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                                          have q60 := Cash.Proof.normSub _ _ _ _ _ q58 q59 (@Cash.Proof.azr (Obj.El q2) q7 q55)
                                          have q65 := @Cash.Proof.cLeaf (Obj.El q2) q7 (Cash.Proof.pre s 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q66 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 s) q65
                                          have q67 := @Cash.Proof.azl (Obj.El q2) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps))
                                          have q68 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q7) q66 q67
                                          have q70 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q7) (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                                          have q71 := @Cash.Proof.azr (Obj.El q2) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps))
                                          have q72 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 s) q70 q71
                                          have q73 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q72 (And.left str)
                                          have q75 := fun (q64 : s ≤ 0) => have q69 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q68 q64 :); have q74 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q69) (Cash.L.negD _ _ 1 q65
                                            (Cash.L.packD _ _ q73)) :); (Cash.L.botD _ q74 :)
                                          have q76 := fun (q54 : Cash.L.D q55 6) => have q63 := (fun (q57 : 0 < s⁻¹) => have q61 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q60 q57 :); have q62 := (Cash.L.intersect _ 1 _
                                            (Cash.L.packD _ _ q61) q54 :); (Cash.L.botD _ q62 :) :); (Or.elim (And.left (And.right q56)) q63 q75 :)
                                          have q79 := @Cash.Proof.cLeaf (Obj.El q2) q7 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q80 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q3) q79
                                          have q81 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q5) q80 (@Cash.Proof.aj _ _ _ _)
                                          have q82 := fun (q78 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q5) => Cash.Proof.certify _ _ _ _ q81 q78
                                          have q84 := @Cash.Proof.cLeaf (Obj.El q2) q7 (Cash.Proof.pre q5 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q85 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q5) q84
                                          have q86 := @Cash.Proof.ajs (Obj.El q2) q7 q55 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q5 1 Cash.Proof.eps))
                                          have q87 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q3) q85 q86
                                          have q88 := fun (q83 : Cash.Proof.cmp Cash.Proof.Kind.gt q5 q3) => Cash.Proof.certify _ _ _ _ q87 q83
                                          have q94 := fun (q1 : ¬q3 = q5) => have q90 := (fun (q77 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                            (Cash.Proof.pre q3 1 Cash.Proof.eps))) 4) => Cash.L.orClash _ _ _ _ (Or.imp q82 q88 (Cash.Proof.neCases _ _ _ q1)) (@Cash.L.weaken _ _ _ 4 6 rfl q77) (@Cash.L.negD _ _ _ _ 5
                                            (@Cash.Proof.both _ _ _ _ _ q55 _ _ _ q84 (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)) (@Cash.L.weaken _ _ _ 4 5 rfl q77)) :); have q92 := (fun (q52 : Cash.L.D
                                            (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (hlog q3) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog q5) 1 Cash.Proof.eps))) 4) =>
                                            Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven _ _ _ q5 _ _ (@Cash.Proof.normAtom _ _ q5) (@Cash.Proof.normAtom (Obj.El q2) q7 (hlog q5))) (@Cash.L.linkGiven _ _ _ q3 _ _
                                            (@Cash.Proof.normAtom _ _ q3) (@Cash.Proof.normAtom (Obj.El q2) q7 (hlog q3))) (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _))
                                            (@Cash.Proof.left0 _ _ _ _ _ _ _ q42 (@Cash.Proof.azl _ _ _)) 1 _ _ 4 (Cash.L.packD _ _ q53) (Cash.L.refute _ _ q76) (Cash.L.refute _ _ q90) (@Cash.L.negD _ _ _ _ 4
                                            (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q38 (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)) q52) rfl :); have q93 := (Cash.L.intersect _ 4 _
                                            (Cash.L.packD _ Cash.Proof.Kind.eq q51) (Cash.L.refute _ _ q92) :); (Cash.L.botD _ q93 :)
                                          exact Classical.byContradiction q94)
  rw [this]; exact Drum.gap

theorem s_z : s⁻¹^1000 ≤ z := by
  have : 1000 * (N0 : ℝˢ)^40 ≤ bell := by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                           let q3 : (Hy ℝ) := hnatCast N0
                                           let q4 := q3 ^ 40
                                           let q5 := 1000 * q4
                                           let q6 := Q 510000000
                                           have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                           let q9 := Ej 0
                                           let q10 := Ej 20
                                           let q11 := Tropic.Op.sub q8 q9 q10
                                           let q12 : (Hy ℝ) := hnatCast Geo.n
                                           let q13 := q12 ^ 1048576
                                           let q14 : (Tropic.Basis q8) := { base := 10657833, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 q9 q6) fun h => q6) (Tropic.fork q8 2
                                                                              (fun h => q9) fun h => q5)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q4) fun h => Tropic.Op.sub q8 q5 q10) (Tropic.fork q8 6 (fun h => q10) fun h => q11)))
                                                                              (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h => Tropic.Op.sub q8 q13 q6) fun h => q13) (Tropic.fork q8 10 (fun h => Tropic.Op.sub q8 q3
                                             (q12 ^ 128)) fun h => q12 ^ 128)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => q3) fun h => Tropic.Step.one q8) (Tropic.fork q8 14 (fun h => q12) fun h => Tropic.Step.cost q8 q9))) }
                                           have q15 := Tropic.spot_intro q8 q14 0 (Tropic.Op.sub q8 q9 q6) 10657833 rfl rfl
                                           have q16 := Tropic.Lin.radd _ _ _ _ q15 _ _ (Tropic.spot_intro q8 q14 1 q6 10657833 rfl rfl) _ _ (Tropic.spot_intro q8 q14 2 q9 10657833 rfl rfl) (Tropic.Op.subRow q8 q9 q6)
                                           have q17 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                           have q19 := Tropic.spot_intro q8 q14 13 (Tropic.Step.one q8) 10657833 rfl rfl
                                           have q22 := fun (q20 : Tropic.Good q8 false false (Tropic.Step.one q8)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q20)
                                           have q23 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.ofOne _ _ _ q19)
                                           have q24 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q14 15 _ 10657833 rfl rfl) (Tropic.Mag.rootMark q8 q9)
                                           let q26 := Tropic.Step.zero q8
                                           have q28 := fun (q25 : Tropic.Good q8 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q8 true true q6) (Tropic.Op.ltNot q8 q26 q6) (@And.left _ _ (@Q_large _))
                                             (Tropic.Step.of_zero q8 q6 true q25)
                                           let q29 := Tropic.Step.two q8
                                           have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q14 _ (@Tropic.Lin.radd q8 q14 q11 _ (@Tropic.spot_intro q8 q14 7 q11 10657833 rfl rfl) q10 _
                                             (Tropic.spot_intro q8 q14 6 q10 10657833 rfl rfl) q9 _ (Tropic.spot_intro q8 q14 2 q9 10657833 rfl rfl) (@Tropic.Op.subRow q8 q9 q10))) _ q16
                                           have q38 := Tropic.Op.scaleMul q8 1000 q4 q5 1 1000 rfl (Tropic.Op.castRow q8 1000)
                                           have q39 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q14 3 q5 10657833 rfl rfl) _ _ (Tropic.spot_intro q8 q14 4 q4 10657833 rfl rfl) _ _ q38
                                           have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q39) _ (@Tropic.Lin.rzNeg q8 q14 _ (@Tropic.Lin.radd q8 q14 _ _ (@Tropic.spot_intro q8 q14 5 _ 10657833 rfl rfl) q10 _
                                             (Tropic.spot_intro q8 q14 6 q10 10657833 rfl rfl) q5 _ (Tropic.spot_intro q8 q14 3 q5 10657833 rfl rfl) (@Tropic.Op.subRow q8 q5 q10)))
                                           have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q14 7 q11 10657833 rfl rfl) _ _ (Tropic.spot_intro q8 q14 6 q10 10657833 rfl rfl) _ _ (Tropic.spot_intro q8 q14 2 q9 10657833 rfl rfl)
                                             (Tropic.Op.subRow q8 q9 q10)
                                           have q42 := Tropic.Lin.rzPlus _ _ _ q41 _ (@Tropic.Lin.rzPlus q8 q14 _ (Tropic.Lin.rzNeg _ _ _ q16) _ (@Tropic.Lin.radd q8 q14 _ _ (@Tropic.spot_intro q8 q14 8 _ 10657833 rfl rfl) q6 _
                                             (Tropic.spot_intro q8 q14 1 q6 10657833 rfl rfl) q13 _ (Tropic.spot_intro q8 q14 9 q13 10657833 rfl rfl) (@Tropic.Op.subRow q8 q13 q6)))
                                           have q43 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q40 _ q42)
                                           have q51 := @Iff.mp _ (Tropic.Good q8 true true q11) (Tropic.Op.leSub q8 q9 q10) (@And.left _ _ (@Ej_trigger _))
                                           have q52 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q8 q14 7 q11 10657833 rfl rfl) q51
                                           have q53 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 q9 q6)) (Tropic.Op.eqSub q8 q9 q6) (And.left (And.right (Ej_trigger 0)))
                                           have q54 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ q15 (Tropic.Step.of_zero _ _ false q53)
                                           have q55 := Tropic.spot_intro q8 q14 8 (Tropic.Op.sub q8 q13 q6) 10657833 rfl rfl
                                           have q56 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q13 q6) (@And.right _ _ Geo.n_trigger))
                                           have q57 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 10657833 0)) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 8))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q55 q56)
                                           have q58 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 7))) q52 _ q57
                                           have q63 := fun (q60 : Tropic.Good q8 true true q13) => have q61 := (Tropic.Step.of_zero q8 q12 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q12 q13 1048575 rfl) (@Tropic.Step.sign_zero q8 q13
                                             (@Tropic.Step.pow_even q8 q12 q13 524288 rfl) q60)) :); (@Iff.mp (0 < q12) (¬Tropic.Good q8 true true q12) (Tropic.Op.ltNot q8 q26 q12) (@And.left _ _ Geo.n_trigger) q61 :)
                                           have q69 := fun (q66 : Tropic.Good q8 false false q13) => have q67 := (Tropic.Step.of_zero q8 q12 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q12 q13 1048575 rfl) q66) :);
                                             (@Iff.mp (0 < q12) (¬Tropic.Good q8 true true q12) (Tropic.Op.ltNot q8 q26 q12) (@And.left _ _ Geo.n_trigger) q67 :)
                                           have q74 := Tropic.spot_intro q8 q14 11 (q12 ^ 128 :) 10657833 rfl rfl
                                           have q77 := fun (q75 : Tropic.Good q8 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q8 true true q12) (Tropic.Op.ltNot q8 q26 q12) (@And.left _ _ Geo.n_trigger)
                                             (Tropic.Step.of_zero q8 q12 true q75)
                                           have q78 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q8 q14 14 q12 10657833 rfl rfl) _ _ q74 _ rfl q77
                                           have q79 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q9 _ q78) 40960
                                           have q81 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q8 q14 q9 _ (@Tropic.Mag.negUnit q8 q14 _ (@Tropic.Mag.ofPow q8 q14 q12 _ (Tropic.spot_intro q8 q14 14 q12 10657833 rfl rfl) q13 _
                                             (Tropic.spot_intro q8 q14 9 q13 10657833 rfl rfl) 1048576 rfl q77))) 5
                                           have q83 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 20 rfl)
                                           have q84 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q10 (Tropic.Step.one q8)) (@Iff.refl _) q83
                                           have q85 := Tropic.Mag.strong _ _ q9 _ _ _ q19 _ _ (Tropic.spot_intro q8 q14 6 q10 10657833 rfl rfl) q84 q22
                                           have q94 := fun (q92 : ¬Tropic.Good q8 true false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q8 true true q6) (Tropic.Op.ltNot q8 q26 q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q92)
                                           have q95 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q8 q14 1 q6 10657833 rfl rfl) (Classical.byContradiction q94)
                                           have q96 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 10657833 1)) q95 (Tropic.Pack.spot (Nat.pow 10657833 0)) (@Tropic.Lin.ofGood q8 q14 _ q11 _ _ _ q15
                                             (Tropic.Step.of_zero _ _ false q53))
                                           have q110 := fun (q105 : ¬Tropic.Cmp q8 q29 q13 q6) => have q106 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q14 1 q6 10657833 rfl rfl) q105 :);
                                             have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 1))) q106 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 8)))
                                             (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q55 q56) :); have q108 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q14 _ q13 _ (@Tropic.Lin.radd q8 q14 _ _ q55 q6 _
                                             (Tropic.spot_intro q8 q14 1 q6 10657833 rfl rfl) q13 _ (Tropic.spot_intro q8 q14 9 q13 10657833 rfl rfl) (@Tropic.Op.subRow q8 q13 q6))) _ q107 :);
                                             (Tropic.Lin.finish q8 q14 true q13 true (Tropic.Pack.spot (Nat.pow 10657833 9)) (Tropic.spot_intro q8 q14 9 q13 10657833 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 10657833 8)) (Tropic.Pack.spot (Nat.pow 10657833 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 9)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 10657833 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 8))))) q108 0 (@Tropic.checked q8 q14 _ 10657833 rfl rfl) q63 :)
                                           have q111 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q14 9 q13 10657833 rfl rfl) _ _ (Tropic.spot_intro q8 q14 1 q6 10657833 rfl rfl) (Classical.byContradiction q110) q69
                                             (Tropic.Mag.twoMark q8 q9)
                                           have q113 := Tropic.spot_intro q8 q14 10 (Tropic.Op.sub q8 q3 (q12 ^ 128) :) 10657833 rfl rfl
                                           have q114 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q3 _) Geo.N0_trigger)
                                           have q126 := Tropic.checked q8 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10657833 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 13)))) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 10657833 13)) 1024) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                             (Nat.pow 10657833 12)) 40) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 4)))) 1024) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 10657833 14)) 128)
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 11)))) 40960))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                             (Nat.pow 10657833 14)) 1048576) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 9))))) 5) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 15))) 5)
                                             (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10657833 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 2)))) 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10657833 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 13)))) 1023) (Tropic.Pack.plus (Tropic.Pack.times
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10657833 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 1)))) 5) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 10657833 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 6)))) 1024))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10657833 4))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 7)))) 1024) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10657833 1)) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 10657833 9)))) 5) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10657833 11)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 10657833 12)))) 40960)))))) 10657833 rfl rfl
                                           have q138 := Tropic.checked q8 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10657833 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 13)))) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10657833 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 10657833 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10657833 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 10657833 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10657833 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 6)))))))) 10657833 rfl rfl
                                           have q144 := fun (q1 : ¬q5 ≤ bell) => have q48 := (fun (q46 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q5 q10)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q5 q10)
                                             (@Tropic.Step.sign_cover q8 _ q46)) :); have q49 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q8 q14 5 _ 10657833 rfl rfl) (Classical.byContradiction q48) :); have q65 := (fun
                                             (q37 : ¬Tropic.Cmp q8 q29 q13 q4) => have q44 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q14 4 q4 10657833 rfl rfl) q37 :); have q45 := (Tropic.Lin.times _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 4))) q44 1000 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ q45 (Tropic.Pack.spot (Nat.pow 10657833 5)) q49 :);
                                             have q59 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q43 _ q50) _ q58 :); (Tropic.Lin.finish q8 q14 true q13 true (Tropic.Pack.spot (Nat.pow 10657833 9))
                                             (Tropic.spot_intro q8 q14 9 q13 10657833 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                             (Nat.pow 10657833 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 10657833 4)) 1000)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 10657833 5)) (Tropic.Pack.spot (Nat.pow 10657833 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 10657833 7)) (Tropic.Pack.spot (Nat.pow 10657833 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10657833 0)) (Tropic.Pack.spot (Nat.pow 10657833 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 10657833 8)) (Tropic.Pack.spot (Nat.pow 10657833 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 9))))))) (Tropic.Pack.plus (Tropic.Pack.times
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 4))) 1000) (Tropic.Pack.spot (Nat.pow 10657833 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 7)))
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10657833 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 8)))))) q59 0 (@Tropic.checked q8 q14 _ 10657833 rfl rfl) q63 :) :);
                                             have q71 := (fun (q36 : Tropic.Good q8 false false q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q65) q69 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q8 q3 q4 39 rfl) q36) :);
                                             have q72 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q8 q14 12 q3 10657833 rfl rfl) _ _ (Tropic.spot_intro q8 q14 4 q4 10657833 rfl rfl) _ rfl q71 :); have q73 := (Tropic.Mag.times _ _ _ _
                                             (Tropic.Mag.ofUnit _ _ q9 _ q72) 1024 :); have q80 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q23 1024) _ (Tropic.Mag.plus _ _ _ _ q73 _ q79) :); have q97 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.spot (Nat.pow 10657833 5)) (@Tropic.Lin.ofGood q8 q14 _ q11 _ _ _ (@Tropic.spot_intro q8 q14 5 _ 10657833 rfl rfl) (Classical.byContradiction q48)) _ q96 :); have q119 := (fun
                                             (q117 : Tropic.Good q8 true true q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q65) q69 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q8 q3 q4 39 rfl) (@Tropic.Step.sign_zero q8 q3
                                             (@trop_hnatCast N0) q117)) :); have q121 := (fun (q112 : (¬Tropic.Cmp q8 q29 q3 (q12 ^ 128) :)) => have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 10657833 11))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q74 q112) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 10))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q113 q114) :);
                                             have q116 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q14 _ q3 _ (@Tropic.Lin.radd q8 q14 _ _ (@Tropic.spot_intro q8 q14 10 _ 10657833 rfl rfl) _ _ q74 q3 _
                                             (Tropic.spot_intro q8 q14 12 q3 10657833 rfl rfl) (@Tropic.Op.subRow q8 q3 _))) _ q115 :); (Tropic.Lin.finish q8 q14 true q3 true (Tropic.Pack.spot (Nat.pow 10657833 12))
                                             (Tropic.spot_intro q8 q14 12 q3 10657833 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10657833 10)) (Tropic.Pack.spot (Nat.pow 10657833 11)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 10657833 10))))) q116 0 (@Tropic.checked q8 q14 _ 10657833 rfl rfl) q119 :) :); have q122 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q14 12 q3 10657833 rfl rfl) _ _ q74
                                             (Classical.byContradiction q121) q71 (Tropic.Mag.twoMark q8 q9) :); have q123 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q111 5) _ (Tropic.Mag.times _ _ _ _ q122 40960) :);
                                             have q140 := (fun (q18 : Tropic.Promo q8 true q6 q9) => have q30 := (Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.promo_cmp _ _ _ _ q18) q28 :); have q31 := (Tropic.Mag.weak _ _ _ q29 _ _
                                             (Tropic.spot_intro q8 q14 2 q9 10657833 rfl rfl) _ _ (@Tropic.spot_intro q8 q14 15 _ 10657833 rfl rfl) (Tropic.Step.cost_lb q8 q9) q30 (Tropic.Mag.twoMark q8 q9) :);
                                             have q32 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q8 q14 1 q6 10657833 rfl rfl) _ _ (Tropic.spot_intro q8 q14 2 q9 10657833 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q18) q28
                                             (Tropic.Mag.twoMark q8 q9) :); have q82 := (Tropic.Mag.plus _ _ _ _ q81 _ (@Tropic.Mag.plus q8 q14 q9 _ (@Tropic.Mag.times q8 q14 q9 _ q24 5) _ (@Tropic.Mag.times q8 q14 q9 _ q31 5)) :);
                                             have q128 := (fun (q35 : Tropic.Cmp q8 q29 q10 q11) => have q86 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q14 q9 _ q32 5) _ (@Tropic.Mag.times q8 q14 q9 _
                                             (@Tropic.Mag.weak q8 q14 q9 q29 q10 _ (Tropic.spot_intro q8 q14 6 q10 10657833 rfl rfl) q11 _ (Tropic.spot_intro q8 q14 7 q11 10657833 rfl rfl) q35 (@Tropic.Step.cmp_z q8 q9 q10 _ q84)
                                             (Tropic.Mag.twoMark q8 q9)) 1024) :); have q87 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q85 1023) _ q86 :); have q100 := (fun (q98 : Tropic.Good q8 true false q11) =>
                                             Tropic.Step.cmp_link _ _ _ _ q35 (Tropic.Step.cmp_z _ _ _ _ q84) (Tropic.Step.sign_zero _ _ q98 q51) :); have q102 := (fun (q88 : ¬Tropic.Cmp q8 q29 q11 q4) =>
                                             have q89 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q14 4 q4 10657833 rfl rfl) q88 :); have q90 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 10657833 4))) q89 1000 :); have q91 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q14 _ q11 _ (@Tropic.Lin.rzPlus q8 q14 _ q40 _ (@Tropic.Lin.rzPlus q8 q14 _ q41 _
                                             (Tropic.Lin.rzNeg _ _ _ q16)))) _ q90 :); (Tropic.Lin.finish q8 q14 true q11 false (Tropic.Pack.spot (Nat.pow 10657833 7)) (Tropic.spot_intro q8 q14 7 q11 10657833 rfl rfl) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 10657833 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                             (Tropic.Pack.spot (Nat.pow 10657833 4)) 1000)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10657833 5)) (Tropic.Pack.spot (Nat.pow 10657833 6)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10657833 7)) (Tropic.Pack.spot
                                             (Nat.pow 10657833 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10657833 0)) (Tropic.Pack.spot
                                             (Nat.pow 10657833 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 2))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 4))) 1000)) (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 10657833 5)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10657833 1)) (Tropic.Pack.spot (Nat.pow 10657833 0))))) (Tropic.Lin.plus _ _ _ _ _ q91 _ q97) 0
                                             (@Tropic.checked q8 q14 _ 10657833 rfl rfl) q100 :) :); have q103 := (Tropic.Step.cmp_link _ _ _ _ q35 (Tropic.Step.cmp_z _ _ _ _ q84) :); have q104 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (Tropic.spot_intro q8 q14 7 q11 10657833 rfl rfl) _ _ (Tropic.spot_intro q8 q14 4 q4 10657833 rfl rfl) (Classical.byContradiction q102) q103 (Tropic.Mag.twoMark q8 q9) :);
                                             have q124 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q104 1024) _ q123 :); have q125 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q80 _ q82) _
                                             (Tropic.Mag.plus _ _ _ _ q87 _ q124) :); have q127 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q8 q14 6 q10 10657833 rfl rfl) q84 q22 _ q125 q126 :);
                                             (Tropic.Mag.finish _ _ q127 :) :); have q129 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q14 7 q11 10657833 rfl rfl) q128 :); have q130 := (Tropic.Lin.plus _ _ _ _ _
                                             (Tropic.Lin.ofZero _ _ false q10 _ q34) (Tropic.Pack.spot (Nat.pow 10657833 7)) q129 :); have q134 := (fun (q33 : ¬Tropic.Cmp q8 q29 q10 q6) =>
                                             have q131 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q14 1 q6 10657833 rfl rfl) q33 :); have q132 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 10657833 1))) q131 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 0))) (Tropic.Lin.ofGood _ _ false q10 true _ _ q15 q53) :); (Tropic.Lin.finish q8 q14 false q10 true
                                             (Tropic.Pack.spot (Nat.pow 10657833 6)) (Tropic.spot_intro q8 q14 6 q10 10657833 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10657833 7)) (Tropic.Pack.spot (Nat.pow 10657833 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 10657833 0)) (Tropic.Pack.spot (Nat.pow 10657833 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 2))))) (Tropic.Pack.spot (Nat.pow 10657833 7)))
                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 0))))) (Tropic.Lin.plus _ _ _ _ _ q130 _ q132) 0
                                             (@Tropic.checked q8 q14 _ 10657833 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q84) :) :); have q135 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q14 6 q10 10657833 rfl rfl) _ _
                                             (Tropic.spot_intro q8 q14 1 q6 10657833 rfl rfl) (Classical.byContradiction q134) (Tropic.Step.cmp_z _ _ _ _ q84) (Tropic.Mag.twoMark q8 q9) :); have q136 := (Tropic.Mag.plus _ _ _ _ q31 _
                                             (Tropic.Mag.plus _ _ _ _ q32 _ q135) :); have q137 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q23 _ q24) _ q136 :); have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _
                                             (Tropic.spot_intro q8 q14 6 q10 10657833 rfl rfl) q84 q22 _ q137 q138 :); (Tropic.Mag.finish _ _ q139 :) :); have q141 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                             (Tropic.spot_intro q8 q14 2 q9 10657833 rfl rfl) q140 :); have q142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 2))) q141 (Tropic.Pack.spot
                                             (Nat.pow 10657833 0)) (@Tropic.Lin.ofGood q8 q14 _ q6 _ _ _ q15 (Tropic.Step.of_zero _ _ false q53)) :);
                                             (Tropic.Lin.finish q8 q14 true q6 true (Tropic.Pack.spot (Nat.pow 10657833 1)) (@Tropic.spot_intro _ _ 1 _ 10657833 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 10657833 0)) (Tropic.Pack.spot (Nat.pow 10657833 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 2))))) (Tropic.Pack.plus
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 10657833 2))) (Tropic.Pack.spot (Nat.pow 10657833 0)))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q142) 0 (@Tropic.checked q8 q14 _ 10657833 rfl rfl)
                                                (@Iff.mp _ _ (Tropic.Op.ltNot q8 q26 q6) (@And.left _ _ (@Q_large _))) :)
                                           exact Classical.byContradiction q144)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := fixed ℝ
   let q3 := s⁻¹
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q4 }
   let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 2 Cash.Proof.eps)
   have q7 := @Cash.L.linkAtom (Obj.El q2) q5 Cash.L.HRules.hyperLaw q6
   have q8 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
   let q10 := Cash.Proof.pre (hlog q3) 1 Cash.Proof.eps
   have q11 := @Cash.Proof.aLeaf (Obj.El q2) q5 q10 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q12 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 q3) (@Cash.Proof.normAtom (Obj.El q2) q5 (hlog q3))
   have q13 := @Cash.Proof.cLeaf (Obj.El q2) q5 q10 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q14 := Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps
   let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   have q16 := Cash.Proof.left1 _ _ _ _ _ q13 (@Cash.Proof.azr (Obj.El q2) q5 q15)
   have q17 := Cash.L.packD _ _ (Cash.L.sqLinked _ _ _ _ _ _ q12 q7 q9 q11 q16)
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q14) (@Eq.refl Bool true)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q10) rfl
   let q20 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   have q21 := @Cash.Proof.aj (Obj.El q2) q5 q20 (Cash.Proof.leaf ⟨2, 0, 0⟩ q10)
   have q22 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ q17) (Cash.Proof.mulL _ _ _ _ _ _ q18 q19 q21)
   let q23 : (Hy ℝ) := hnatCast N0
   have q24 := Cash.Proof.preB q23 _ _ _ 2 2 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
   have q26 := Cash.Proof.preB q23 _ _ _ 1 1 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
   have q28 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ q23 _ (@Cash.Proof.normAtom _ _ q23)) q27
   have q29 := Cash.Proof.preB q23 _ _ _ 4 1 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
   have q31 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q28 q25) (@Cash.Proof.normAtom (Obj.El q2) q5 q23) q30
   have q32 := Cash.Proof.preB q23 _ _ _ 5 5 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
   have q34 := Cash.Proof.preB q23 _ _ _ 10 10 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
   have q36 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q31 q33) q35
   have q37 := Cash.Proof.preB q23 _ _ _ 20 20 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
   let q39 := Cash.Proof.pre q23 40 Cash.Proof.eps
   have q40 := @Cash.Proof.cLeaf (Obj.El q2) q5 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q41 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q36 q38) q40
   let q42 := Cash.Proof.pre (hlog s) 1 Cash.Proof.eps
   have q43 := @Cash.Proof.cLeaf (Obj.El q2) q5 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 (hlog s)) q43
   have q45 := Cash.Proof.normSub _ _ _ _ _ q41 q44 (@Cash.Proof.aj _ _ _ _)
   have q46 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q45 (And.right str)
   have q47 := @Cash.Proof.cLeaf (Obj.El q2) q5 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q48 := @Cash.Proof.cLeaf (Obj.El q2) q5 q42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q49 := Cash.Proof.both _ _ _ _ _ _ _ q47 q48 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q50 := @Cash.L.unpackD (Obj.El q2) q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) (Cash.Proof.leaf ⟨1, 0, 0⟩ q42)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q49 (Cash.L.packD _ _ q46))
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125, 0, 31⟩) (⟨125, 0, 31⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q39) rfl
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨125, 0, 31⟩) (⟨125, 0, 31⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q42) rfl
   have q53 := Cash.Proof.mulL _ _ _ _ _ _ q51 q52 (@Cash.Proof.aj _ _ _ _)
   let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 14 Cash.Proof.eps)
   let q56 := Cash.Proof.pre (Cash.L.Lg q55) 1 Cash.Proof.eps
   let q57 := Cash.Proof.leaf ⟨1, 0, 0⟩ q56
   let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 15 Cash.Proof.eps)
   let q59 := Cash.Proof.pre (Cash.L.Lg q58) 1 Cash.Proof.eps
   let q60 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   let q61 := Cash.Proof.node (Cash.Proof.node q57 (Cash.Proof.leaf ⟨0, 1, 0⟩ q59)) q60
   have q62 := @Cash.L.linkAtom (Obj.El q2) q5 Cash.L.HRules.hyperLaw q55
   have q63 := @Cash.L.linkAtom (Obj.El q2) q5 Cash.L.HRules.hyperLaw q58
   have q64 := Cash.Proof.preB q3 _ _ _ 14 1 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
   have q66 := @Cash.Proof.cLeaf (Obj.El q2) q5 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q67 := @Cash.Proof.cLeaf (Obj.El q2) q5 q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q59
   have q69 := Cash.Proof.left0 _ _ _ _ _ q67 (@Cash.Proof.azl (Obj.El q2) q5 q68)
   have q70 := Cash.Proof.both _ _ _ _ _ _ _ q69 q66 (@Cash.Proof.azr (Obj.El q2) q5 q68)
   have q71 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q62 q12 q63 q65 (@Cash.Proof.aj (Obj.El q2) q5 q57 q60) q70
   have q74 := Cash.Proof.preB q3 _ _ _ 7 7 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
   let q77 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 7 Cash.Proof.eps)
   have q78 := Cash.Proof.preB q3 _ _ _ 6 1 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q78 rfl
   let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 6 Cash.Proof.eps)
   have q82 := Cash.Proof.preB q3 _ _ _ 3 3 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q82 rfl
   let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 3 Cash.Proof.eps)
   have q86 := Cash.Proof.preB q3 _ _ _ 2 1 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
   let q90 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)
   have q91 := And.right (@Cash.Rules.inv_rule (Obj.El q2) q5 s)
   have q93 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 s) (@Cash.Proof.normAtom (Obj.El q2) q5 s) (@Cash.Proof.normAtom (Obj.El q2) q5 q3)
   have q94 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q5) (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q95 := Cash.Proof.normSub _ _ _ _ _ q93 q94 (@Cash.Proof.azr (Obj.El q2) q5 q90)
   have q100 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre s 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q101 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 s) q100
   have q102 := @Cash.Proof.azl (Obj.El q2) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps))
   have q103 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q5) q101 q102
   have q105 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q5) (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q106 := @Cash.Proof.azr (Obj.El q2) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s 1 Cash.Proof.eps))
   have q107 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 s) q105 q106
   have q108 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q107 (And.left str)
   have q110 := fun (q99 : s ≤ 0) => have q104 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q103 q99 :); have q109 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q104) (Cash.L.negD _ _ 1 q100 (Cash.L.packD _ _ q108)) :);
     (Cash.L.botD _ q109 :)
   have q111 := fun (q89 : Cash.L.D q90 6) => have q98 := (fun (q92 : 0 < s⁻¹) => have q96 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q95 q92 :); have q97 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q96) q89 :);
     (Cash.L.botD _ q97 :) :); (Or.elim (And.left (And.right q91)) q98 q110 :)
   have q113 := fun (q88 : Cash.L.D q6 6) => Cash.L.Product.conflict _ _ _ q9 _ _ _ (Cash.L.refute _ _ q111) (Cash.L.refute _ _ q111) q88 rfl
   have q115 := fun (q84 : Cash.L.D q85 6) => Cash.L.Product.conflict _ _ _ q87 _ _ _ (Cash.L.refute _ _ q113) (Cash.L.refute _ _ q111) q84 rfl
   have q117 := fun (q80 : Cash.L.D q81 6) => Cash.L.Product.conflict _ _ _ q83 _ _ _ (Cash.L.refute _ _ q115) (Cash.L.refute _ _ q115) q80 rfl
   have q119 := fun (q76 : Cash.L.D q77 6) => Cash.L.Product.conflict _ _ _ q79 _ _ _ (Cash.L.refute _ _ q117) (Cash.L.refute _ _ q111) q76 rfl
   have q121 := fun (q73 : Cash.L.D q55 6) => Cash.L.Product.conflict _ _ _ q75 _ _ _ (Cash.L.refute _ _ q119) (Cash.L.refute _ _ q119) q73 rfl
   have q123 := fun (q72 : Cash.L.D q58 6) => Cash.L.Product.conflict _ _ _ q65 _ _ _ (Cash.L.refute _ _ q121) (Cash.L.refute _ _ q111) q72 rfl
   have q124 := @Cash.L.weaken (Obj.El q2) _ q58 1 3 rfl (Cash.L.refute _ _ q123)
   have q125 := @Cash.Proof.cLeaf (Obj.El q2) q5 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q126 := @Cash.Proof.cLeaf (Obj.El q2) q5 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q127 := @Cash.Proof.cLeaf (Obj.El q2) q5 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q128 := @Cash.Proof.both (Obj.El q2) _ q57 (Cash.Proof.leaf ⟨0, 1, 0⟩ q59) (Cash.Proof.leaf ⟨0, 1, 0⟩ q56) q68 Cash.Proof.z Cash.Proof.z Cash.Proof.z q126 q127 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q129 := Cash.Proof.both _ _ _ _ _ _ _ q128 q125 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q131 := fun (q54 : Cash.L.D q61 3) => Cash.L.orClash _ _ _ _ q71 q124 (Cash.L.negD _ _ _ q129 q54)
   have q132 := @Cash.L.unpackD (Obj.El q2) q5 q61 Cash.Proof.Kind.eq (Cash.L.refute _ _ q131)
   have q133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q10) rfl
   have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q56) (@Eq.refl Bool true)
   have q135 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q59) rfl
   let q136 := Cash.Proof.leaf ⟨1, 0, 3⟩ q56
   let q137 := Cash.Proof.leaf ⟨0, 1, 3⟩ q59
   have q138 := Cash.Proof.mulL _ _ _ _ _ _ q134 q135 (@Cash.Proof.aj (Obj.El q2) q5 q136 q137)
   have q139 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.node q136 q137) (Cash.Proof.leaf ⟨1, 0, 3⟩ q10)
   have q140 := Cash.Proof.heqMul _ _ _ q132 (Cash.Proof.mulL _ _ _ _ _ _ q138 q133 q139)
   have q141 := Cash.Proof.preB q3 _ _ _ 125 125 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q142 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q141 rfl
   let q143 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 125 Cash.Proof.eps)
   have q144 := @Cash.L.linkAtom (Obj.El q2) q5 Cash.L.HRules.hyperLaw q143
   have q145 := @Cash.L.linkAtom (Obj.El q2) q5 Cash.L.HRules.hyperLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 250 Cash.Proof.eps))
   let q146 := Cash.Proof.pre (Cash.L.Lg q143) 1 Cash.Proof.eps
   have q147 := @Cash.Proof.aLeaf (Obj.El q2) q5 q146 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q148 := @Cash.Proof.cLeaf (Obj.El q2) q5 q146 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q149 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 250 Cash.Proof.eps))) 1 Cash.Proof.eps
   let q150 := Cash.Proof.leaf ⟨1, 0, 0⟩ q149
   have q151 := Cash.Proof.left0 _ _ _ _ _ q148 (@Cash.Proof.azl (Obj.El q2) q5 q150)
   have q152 := Cash.L.sqLinked _ _ _ _ _ _ q144 q145 q142 q147 q151
   have q153 := @Cash.Proof.cLeaf (Obj.El q2) q5 q149 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q154 := Cash.Proof.both _ _ _ _ _ _ _ q148 q153 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q155 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q146) (@Eq.refl Bool true)
   have q156 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q149) rfl
   let q157 := Cash.Proof.leaf ⟨1, 0, 0⟩ q146
   let q158 := Cash.Proof.leaf ⟨0, 1, 1⟩ q149
   have q159 := Cash.Proof.mulL _ _ _ _ _ _ q155 q156 (@Cash.Proof.aj (Obj.El q2) q5 q157 q158)
   have q160 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos (Obj.El q2) q5 (⟨1, 0, 1⟩) rfl) q159 (Cash.L.negD _ _ 4 q154 (Cash.L.packD _ _ q152))
   have q161 := @Cash.L.unpackD (Obj.El q2) q5 (Cash.Proof.node q157 q158) Cash.Proof.Kind.eq q160
   have q162 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 31⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q146) rfl
   have q163 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 31⟩) (⟨0, 1, 63⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q149) rfl
   let q164 := Cash.Proof.leaf ⟨0, 1, 63⟩ q149
   have q165 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.leaf ⟨1, 0, 31⟩ q146) q164
   have q166 := Cash.Proof.heqMul _ _ _ q161 (Cash.Proof.mulL _ _ _ _ _ _ q162 q163 q165)
   let q168 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 124 Cash.Proof.eps)
   let q169 := Cash.Proof.pre (Cash.L.Lg q168) 1 Cash.Proof.eps
   let q170 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   let q171 := Cash.Proof.node (Cash.Proof.node q157 (Cash.Proof.leaf ⟨0, 1, 0⟩ q169)) q170
   have q172 := @Cash.L.linkAtom (Obj.El q2) q5 Cash.L.HRules.hyperLaw q168
   have q173 := Cash.Proof.preB q3 _ _ _ 124 1 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q174 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q173 rfl
   let q175 := Cash.Proof.leaf ⟨1, 0, 0⟩ q169
   have q176 := @Cash.Proof.cLeaf (Obj.El q2) q5 q169 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q177 := @Cash.Proof.left1 (Obj.El q2) _ q157 (Cash.Proof.leaf ⟨0, 1, 0⟩ q169) q175 Cash.Proof.z q157 q176 (@Cash.Proof.azr (Obj.El q2) q5 q157)
   have q178 := Cash.Proof.both _ _ _ _ _ _ _ q177 q66 (@Cash.Proof.azr (Obj.El q2) q5 q157)
   have q179 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q172 q12 q144 q174 (@Cash.Proof.aj (Obj.El q2) q5 q175 q60) q178
   have q182 := Cash.Proof.preB q3 _ _ _ 62 62 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q182 rfl
   let q185 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 62 Cash.Proof.eps)
   have q186 := Cash.Proof.preB q3 _ _ _ 31 31 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q187 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q186 rfl
   let q189 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 31 Cash.Proof.eps)
   have q190 := Cash.Proof.preB q3 _ _ _ 30 1 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q190 rfl
   let q193 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 30 Cash.Proof.eps)
   have q194 := Cash.Proof.preB q3 _ _ _ 15 15 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q195 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q194 rfl
   have q197 := fun (q192 : Cash.L.D q193 6) => Cash.L.Product.conflict _ _ _ q195 _ _ _ (Cash.L.refute _ _ q123) (Cash.L.refute _ _ q123) q192 rfl
   have q199 := fun (q188 : Cash.L.D q189 6) => Cash.L.Product.conflict _ _ _ q191 _ _ _ (Cash.L.refute _ _ q197) (Cash.L.refute _ _ q111) q188 rfl
   have q201 := fun (q184 : Cash.L.D q185 6) => Cash.L.Product.conflict _ _ _ q187 _ _ _ (Cash.L.refute _ _ q199) (Cash.L.refute _ _ q199) q184 rfl
   have q203 := fun (q181 : Cash.L.D q168 6) => Cash.L.Product.conflict _ _ _ q183 _ _ _ (Cash.L.refute _ _ q201) (Cash.L.refute _ _ q201) q181 rfl
   have q205 := fun (q180 : Cash.L.D q143 6) => Cash.L.Product.conflict _ _ _ q174 _ _ _ (Cash.L.refute _ _ q203) (Cash.L.refute _ _ q111) q180 rfl
   have q206 := @Cash.L.weaken (Obj.El q2) _ q143 1 3 rfl (Cash.L.refute _ _ q205)
   have q207 := fun (q167 : Cash.L.D q171 3) => Cash.L.orClash _ _ _ _ q179 q206 q167
   have q208 := @Cash.L.unpackD (Obj.El q2) q5 q171 Cash.Proof.Kind.eq (Cash.L.refute _ _ q207)
   have q209 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q10) rfl
   have q210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q146) rfl
   have q211 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q169) (@Eq.refl Bool true)
   let q212 := Cash.Proof.leaf ⟨0, 1, 31⟩ q146
   let q213 := Cash.Proof.leaf ⟨1, 0, 31⟩ q169
   have q214 := Cash.Proof.mulL _ _ _ _ _ _ q210 q211 (@Cash.Proof.aj (Obj.El q2) q5 q212 q213)
   let q215 := Cash.Proof.leaf ⟨1, 0, 31⟩ q10
   have q216 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.node q212 q213) q215
   have q217 := Cash.Proof.heqMul _ _ _ q208 (Cash.Proof.mulL _ _ _ _ _ _ q214 q209 q216)
   have q218 := @Cash.Proof.cLeaf (Obj.El q2) q5 q146 (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) rfl
   have q219 := @Cash.Proof.right0 (Obj.El q2) _ q212 q213 (Cash.Proof.leaf ⟨1, 0, 31⟩ q146) Cash.Proof.z q213 q218 (@Cash.Proof.azl (Obj.El q2) q5 q213)
   have q220 := Cash.Proof.left0 _ _ _ _ _ q219 (@Cash.Proof.aj (Obj.El q2) q5 q213 q164)
   have q221 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.node q213 q164) q215
   have q222 := Cash.Proof.hadd _ _ _ _ _ q166 q217 (Cash.Proof.right0 _ _ _ _ _ q220 q221)
   have q223 := @Cash.Proof.aLeaf (Obj.El q2) q5 q10 (⟨1, 0, 3⟩) (⟨1, 0, 31⟩) (⟨9, 0, 31⟩) rfl
   let q224 := Cash.Proof.node q136 q213
   let q225 := Cash.Proof.node q164 q137
   have q226 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q5 q136 q213) (@Cash.Proof.ajs (Obj.El q2) q5 q137 q164) (@Cash.Proof.aj (Obj.El q2) q5 q224 q225)
   let q227 := Cash.Proof.leaf ⟨9, 0, 31⟩ q10
   have q228 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.node q224 q225) q227
   have q229 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q140 q222 (Cash.Proof.both _ _ _ _ _ _ _ q226 q223 q228)
   have q230 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q50 q53) q229 (@Cash.Proof.both _ _ _ _ _ q227 _ _ _ (@Cash.Proof.right0 _ _ q224 q225 _ _ _ (@Cash.Proof.aj _ _ _ q224) (@Cash.Proof.aj _ _ _ q225))
     (@Cash.Proof.ajs _ _ _ q227) (@Cash.Proof.aj _ _ _ _))
   have q231 := Cash.Proof.preB q3 _ _ _ 250 250 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q232 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q231 rfl
   have q233 := @Cash.Proof.aLeaf (Obj.El q2) q5 q149 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q234 := @Cash.L.linkAtom (Obj.El q2) q5 Cash.L.HRules.hyperLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 500 Cash.Proof.eps))
   have q235 := @Cash.Proof.cLeaf (Obj.El q2) q5 q149 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q236 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 500 Cash.Proof.eps))) 1 Cash.Proof.eps
   let q237 := Cash.Proof.leaf ⟨1, 0, 0⟩ q236
   have q238 := Cash.Proof.left0 _ _ _ _ _ q235 (@Cash.Proof.azl (Obj.El q2) q5 q237)
   have q239 := Cash.L.sqLinked _ _ _ _ _ _ q145 q234 q232 q233 q238
   have q240 := @Cash.Proof.cLeaf (Obj.El q2) q5 q236 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q241 := Cash.Proof.both _ _ _ _ _ _ _ q235 q240 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q242 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q149) rfl
   have q243 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q236) rfl
   have q244 := Cash.Proof.mulL _ _ _ _ _ _ q242 q243 (@Cash.Proof.aj _ _ q150 _)
   have q245 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos (Obj.El q2) q5 (⟨1, 0, 1⟩) rfl) q244 (Cash.L.negD _ _ 4 q241 (Cash.L.packD _ _ q239))
   have q246 := @Cash.L.unpackD (Obj.El q2) q5 (Cash.Proof.node q150 (Cash.Proof.leaf ⟨0, 1, 1⟩ q236)) Cash.Proof.Kind.eq q245
   have q247 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 63⟩) (⟨1, 0, 63⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q149) rfl
   have q248 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 63⟩) (⟨0, 1, 127⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q236) rfl
   have q249 := Cash.Proof.mulL _ _ _ _ _ _ q247 q248 (@Cash.Proof.aj _ _ _ _)
   have q250 := @Cash.L.linkAtom (Obj.El q2) q5 Cash.L.HRules.hyperLaw q193
   have q251 := @Cash.Proof.aLeaf (Obj.El q2) q5 q59 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q252 := @Cash.Proof.cLeaf (Obj.El q2) q5 q59 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q253 := Cash.Proof.pre (Cash.L.Lg q193) 1 Cash.Proof.eps
   let q254 := Cash.Proof.leaf ⟨1, 0, 0⟩ q253
   have q255 := Cash.Proof.left0 _ _ _ _ _ q252 (@Cash.Proof.azl (Obj.El q2) q5 q254)
   have q256 := Cash.L.sqLinked _ _ _ _ _ _ q63 q250 q195 q251 q255
   have q257 := @Cash.Proof.cLeaf (Obj.El q2) q5 q253 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q258 := Cash.Proof.both _ _ _ _ _ _ _ q252 q257 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q259 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q59) rfl
   have q260 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q253) rfl
   have q261 := Cash.Proof.mulL _ _ _ _ _ _ q259 q260 (@Cash.Proof.aj _ _ q68 _)
   have q262 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos (Obj.El q2) q5 (⟨1, 0, 1⟩) rfl) q261 (Cash.L.negD _ _ 4 q258 (Cash.L.packD _ _ q256))
   have q263 := @Cash.L.unpackD (Obj.El q2) q5 (Cash.Proof.node q68 (Cash.Proof.leaf ⟨0, 1, 1⟩ q253)) Cash.Proof.Kind.eq q262
   have q264 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q59) rfl
   have q265 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 3⟩) (⟨0, 1, 7⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q253) rfl
   have q266 := Cash.Proof.mulL _ _ _ _ _ _ q264 q265 (@Cash.Proof.aj _ _ _ _)
   have q267 := @Cash.L.linkAtom (Obj.El q2) q5 Cash.L.HRules.hyperLaw q185
   let q268 := Cash.Proof.pre (Cash.L.Lg q185) 1 Cash.Proof.eps
   have q269 := @Cash.Proof.aLeaf (Obj.El q2) q5 q268 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q270 := @Cash.Proof.cLeaf (Obj.El q2) q5 q268 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q271 := @Cash.Proof.left1 (Obj.El q2) _ q175 (Cash.Proof.leaf ⟨0, 2, 0⟩ q268) (Cash.Proof.leaf ⟨2, 0, 0⟩ q268) Cash.Proof.z q175 q270 (@Cash.Proof.azr (Obj.El q2) q5 q175)
   have q272 := Cash.L.sqLinked _ _ _ _ _ _ q267 q172 q183 q269 q271
   have q273 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q169) rfl
   have q274 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 31⟩) (⟨1, 0, 15⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q268) (@Eq.refl Bool true)
   let q275 := Cash.Proof.leaf ⟨1, 0, 15⟩ q268
   have q276 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.leaf ⟨0, 1, 31⟩ q169) q275
   have q277 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q272)) (Cash.Proof.mulL _ _ _ _ _ _ q273 q274 q276)
   have q278 := @Cash.L.linkAtom (Obj.El q2) q5 Cash.L.HRules.hyperLaw q77
   let q279 := Cash.Proof.pre (Cash.L.Lg q77) 1 Cash.Proof.eps
   have q280 := @Cash.Proof.aLeaf (Obj.El q2) q5 q279 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q281 := @Cash.Proof.cLeaf (Obj.El q2) q5 q279 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q282 := @Cash.Proof.left1 (Obj.El q2) _ q57 (Cash.Proof.leaf ⟨0, 2, 0⟩ q279) (Cash.Proof.leaf ⟨2, 0, 0⟩ q279) Cash.Proof.z q57 q281 (@Cash.Proof.azr (Obj.El q2) q5 q57)
   have q283 := Cash.L.sqLinked _ _ _ _ _ _ q278 q62 q75 q280 q282
   have q284 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q56) rfl
   have q285 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 3⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q279) (@Eq.refl Bool true)
   let q286 := Cash.Proof.leaf ⟨1, 0, 1⟩ q279
   have q287 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.leaf ⟨0, 1, 3⟩ q56) q286
   have q288 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q283)) (Cash.Proof.mulL _ _ _ _ _ _ q284 q285 q287)
   have q289 := Cash.Proof.hadd _ _ _ _ _ q277 q288 (@Cash.Proof.both _ _ _ q275 _ q286 _ _ _ (@Cash.Proof.ajs _ _ _ _) (@Cash.Proof.aj _ _ q275 q286) (@Cash.Proof.aj _ _ _ _))
   have q290 := @Cash.L.linkAtom (Obj.El q2) q5 Cash.L.HRules.hyperLaw q85
   have q291 := @Cash.L.linkAtom (Obj.El q2) q5 Cash.L.HRules.hyperLaw q81
   let q292 := Cash.Proof.pre (Cash.L.Lg q85) 1 Cash.Proof.eps
   have q293 := @Cash.Proof.aLeaf (Obj.El q2) q5 q292 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q294 := @Cash.Proof.cLeaf (Obj.El q2) q5 q292 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q295 := Cash.Proof.pre (Cash.L.Lg q81) 1 Cash.Proof.eps
   let q296 := Cash.Proof.leaf ⟨1, 0, 0⟩ q295
   have q297 := Cash.Proof.left0 _ _ _ _ _ q294 (@Cash.Proof.azl (Obj.El q2) q5 q296)
   have q298 := Cash.L.sqLinked _ _ _ _ _ _ q290 q291 q83 q293 q297
   have q299 := @Cash.Proof.cLeaf (Obj.El q2) q5 q295 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q300 := Cash.Proof.both _ _ _ _ _ _ _ q294 q299 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q301 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q292) (@Eq.refl Bool true)
   have q302 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q295) rfl
   let q303 := Cash.Proof.leaf ⟨1, 0, 0⟩ q292
   let q304 := Cash.Proof.leaf ⟨0, 1, 1⟩ q295
   have q305 := Cash.Proof.mulL _ _ _ _ _ _ q301 q302 (@Cash.Proof.aj (Obj.El q2) q5 q303 q304)
   have q306 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos (Obj.El q2) q5 (⟨1, 0, 1⟩) rfl) q305 (Cash.L.negD _ _ 4 q300 (Cash.L.packD _ _ q298))
   have q307 := @Cash.L.unpackD (Obj.El q2) q5 (Cash.Proof.node q303 q304) Cash.Proof.Kind.eq q306
   have q308 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q289 q307 (@Cash.Proof.right0 _ _ q303 q304 _ _ _ (@Cash.Proof.left1 _ _ _ _ q303 _ _ (@Cash.Proof.aj _ _ _ q303) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ q304))
   have q309 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q263 q266) q308 (@Cash.Proof.both _ _ _ _ _ q304 _ _ _ (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
     (@Cash.Proof.aj _ _ _ q304) (@Cash.Proof.aj _ _ _ _))
   have q310 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q246 q249) q309 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
     (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
   have q311 := @Cash.Proof.cLeaf (Obj.El q2) q5 q56 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
   have q312 := @Cash.Proof.cLeaf (Obj.El q2) q5 q169 (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) rfl
   have q313 := @Cash.Proof.both (Obj.El q2) _ q136 q213 (Cash.Proof.leaf ⟨0, 1, 3⟩ q56) (Cash.Proof.leaf ⟨0, 1, 31⟩ q169) Cash.Proof.z Cash.Proof.z Cash.Proof.z q311 q312 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   let q314 := Cash.Proof.leaf ⟨125, 0, 31⟩ q39
   have q315 := Cash.Proof.left1 _ _ _ _ _ q313 (@Cash.Proof.azr (Obj.El q2) q5 q314)
   have q316 := @Cash.Proof.cLeaf (Obj.El q2) q5 q149 (⟨0, 1, 63⟩) (⟨1, 0, 63⟩) rfl
   have q317 := @Cash.Proof.cLeaf (Obj.El q2) q5 q59 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
   let q318 := Cash.Proof.node (Cash.Proof.node q275 q286) q303
   have q319 := Cash.Proof.right0 _ _ _ _ _ q317 (@Cash.Proof.azl (Obj.El q2) q5 q318)
   have q320 := Cash.Proof.both _ _ _ _ _ _ _ q316 q319 (@Cash.Proof.azl (Obj.El q2) q5 q318)
   have q321 := Cash.Proof.both _ _ _ _ _ _ _ q315 q320 (@Cash.Proof.aj (Obj.El q2) q5 q314 q318)
   let q322 := Cash.Proof.leaf ⟨0, 1, 127⟩ q236
   have q323 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.leaf ⟨125, 0, 31⟩ q42) q304
   let q324 := Cash.Proof.leaf ⟨0, 1, 7⟩ q253
   let q325 := Cash.Proof.node (Cash.Proof.leaf ⟨125, 0, 31⟩ q42) q304
   have q326 := Cash.Proof.right1 _ _ _ _ _ q323 (@Cash.Proof.aj (Obj.El q2) q5 q324 q325)
   let q327 := Cash.Proof.node q322 q227
   let q328 := Cash.Proof.node q324 q325
   have q329 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Obj.El q2) q5 q227 q322) q326 (@Cash.Proof.aj (Obj.El q2) q5 q327 q328)
   have q330 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.node q314 q318) (Cash.Proof.node q327 q328)
   have q331 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q230 q310 (Cash.Proof.both _ _ _ _ _ _ _ q321 q329 q330)
   let q333 := Cash.Proof.node q303 (Cash.Proof.node q20 q170)
   have q334 := @Cash.Proof.cLeaf (Obj.El q2) q5 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q335 := @Cash.Proof.both (Obj.El q2) _ q20 q170 q15 q60 Cash.Proof.z Cash.Proof.z Cash.Proof.z q334 q66 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q336 := @Cash.Proof.left1 (Obj.El q2) _ q303 (Cash.Proof.node q20 q170) (Cash.Proof.node q15 q60) Cash.Proof.z q303 q335 (@Cash.Proof.azr (Obj.El q2) q5 q303)
   have q337 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q7 q12 q290 q87 (@Cash.Proof.aj (Obj.El q2) q5 q15 q60) q336
   have q338 := @Cash.L.weaken (Obj.El q2) _ q85 1 3 rfl (Cash.L.refute _ _ q115)
   have q339 := fun (q332 : Cash.L.D q333 3) => Cash.L.orClash _ _ _ _ q337 q338 q332
   have q340 := @Cash.L.unpackD (Obj.El q2) q5 q333 Cash.Proof.Kind.eq (Cash.L.refute _ _ q339)
   have q341 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q292) rfl
   have q342 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q14) rfl
   have q343 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q10) rfl
   have q344 := @Cash.Proof.mulL (Obj.El q2) _ q20 q170 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q15 q60 (Cash.Proof.node q15 q60) q342 q343 (@Cash.Proof.aj (Obj.El q2) q5 q15 q60)
   let q345 := Cash.Proof.leaf ⟨0, 1, 0⟩ q292
   have q346 := @Cash.Proof.aj (Obj.El q2) q5 q345 (Cash.Proof.node q15 q60)
   have q347 := Cash.Proof.heqMul _ _ _ q340 (Cash.Proof.mulL _ _ _ _ _ _ q341 q344 q346)
   have q348 := Cash.Proof.preB q3 _ _ _ 500 500 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
   have q349 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q348 rfl
   have q350 := @Cash.Proof.aLeaf (Obj.El q2) q5 q236 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q351 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1000 Cash.Proof.eps)
   have q352 := @Cash.L.linkAtom (Obj.El q2) q5 Cash.L.HRules.hyperLaw q351
   have q353 := @Cash.Proof.cLeaf (Obj.El q2) q5 q236 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q354 := Cash.Proof.pre (Cash.L.Lg q351) 1 Cash.Proof.eps
   let q355 := Cash.Proof.leaf ⟨1, 0, 0⟩ q354
   have q356 := Cash.Proof.left0 _ _ _ _ _ q353 (@Cash.Proof.azl (Obj.El q2) q5 q355)
   have q357 := Cash.L.sqLinked _ _ _ _ _ _ q234 q352 q349 q350 q356
   have q358 := @Cash.Proof.cLeaf (Obj.El q2) q5 q354 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q359 := Cash.Proof.both _ _ _ _ _ _ _ q353 q358 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q360 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q236) rfl
   have q361 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q354) rfl
   have q362 := Cash.Proof.mulL _ _ _ _ _ _ q360 q361 (@Cash.Proof.aj _ _ q237 _)
   have q363 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos (Obj.El q2) q5 (⟨1, 0, 1⟩) rfl) q362 (Cash.L.negD _ _ 4 q359 (Cash.L.packD _ _ q357))
   have q364 := @Cash.L.unpackD (Obj.El q2) q5 (Cash.Proof.node q237 (Cash.Proof.leaf ⟨0, 1, 1⟩ q354)) Cash.Proof.Kind.eq q363
   have q365 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 127⟩) (⟨1, 0, 127⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q236) rfl
   have q366 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 127⟩) (⟨0, 1, 255⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q354) rfl
   have q367 := Cash.Proof.mulL _ _ _ _ _ _ q365 q366 (@Cash.Proof.aj _ _ _ _)
   have q368 := Cash.Proof.hadd _ _ _ _ _ q347 (Cash.Proof.heqMul _ _ _ q364 q367) (@Cash.Proof.left1 _ _ q345 _ _ _ _ (@Cash.Proof.both _ _ q15 q60 _ _ _ _ _ (@Cash.Proof.aj _ _ q15 _) (@Cash.Proof.ajs _ _ q60 _) (@Cash.Proof.aj _ _ _ _))
     (@Cash.Proof.aj _ _ q345 _))
   let q370 := Cash.Proof.pre (hlog z) 1 Cash.Proof.eps
   let q371 := Cash.Proof.leaf ⟨1, 0, 0⟩ q370
   have q372 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 z) (@Cash.Proof.normAtom (Obj.El q2) q5 (hlog z))
   have q373 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre z 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q374 := @Cash.Proof.left1 (Obj.El q2) _ q351 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre z 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre z 1 Cash.Proof.eps)) Cash.Proof.z q351 q373 (@Cash.Proof.azr
     (Obj.El q2) q5 q351)
   have q375 := @Cash.Proof.cLeaf (Obj.El q2) q5 q370 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q376 := Cash.Proof.left0 _ _ _ _ _ q375 (@Cash.Proof.azl (Obj.El q2) q5 q355)
   have q377 := @Cash.Proof.azr (Obj.El q2) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre z 1 Cash.Proof.eps))
   have q378 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 z) q105 q377
   have q379 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q378 (And.left ztr)
   have q380 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 q3)
   have q381 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q380 q9) (@Cash.Proof.normAtom (Obj.El q2) q5 q3) q87
   have q382 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q381 q83) (@Cash.Proof.normAtom (Obj.El q2) q5 q3) q79
   have q383 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q382 q75) (@Cash.Proof.normAtom (Obj.El q2) q5 q3) q65
   have q384 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q383 q195) (@Cash.Proof.normAtom (Obj.El q2) q5 q3) q191
   have q385 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q384 q187) q183
   have q386 := Cash.Proof.powSucc _ _ _ _ _ q385 (@Cash.Proof.normAtom (Obj.El q2) q5 q3) q174
   have q387 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q386 q142) q232
   have q388 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre z 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q389 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 z) q388
   have q390 := @Cash.Proof.aj (Obj.El q2) q5 q351 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre z 1 Cash.Proof.eps))
   have q391 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q387 q349) q389 q390
   have q393 := @Cash.Proof.cLeaf (Obj.El q2) q5 q370 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q394 := @Cash.Proof.cLeaf (Obj.El q2) q5 q354 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q395 := Cash.Proof.both _ _ _ _ _ _ _ q393 q394 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q399 := @Cash.Proof.hpos (Obj.El q2) q5 (⟨1, 0, 255⟩) rfl
   have q400 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 255⟩) (⟨0, 1, 255⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q370) rfl
   have q401 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 255⟩) (⟨1, 0, 255⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q354) rfl
   have q402 := Cash.Proof.mulL _ _ _ _ _ _ q400 q401 (@Cash.Proof.aj _ _ _ _)
   have q403 := @Cash.L.linkAtom (Obj.El q2) q5 Cash.L.HRules.hyperLaw q189
   let q404 := Cash.Proof.pre (Cash.L.Lg q189) 1 Cash.Proof.eps
   have q405 := @Cash.Proof.aLeaf (Obj.El q2) q5 q404 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q406 := @Cash.Proof.cLeaf (Obj.El q2) q5 q404 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q407 := @Cash.Proof.azr (Obj.El q2) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q268)
   have q408 := Cash.L.sqLinked _ _ _ _ _ _ q403 q267 q187 q405 (Cash.Proof.left1 _ _ _ _ _ q406 q407)
   have q409 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 15⟩) (⟨0, 1, 15⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q268) rfl
   have q410 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 15⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q404) (@Eq.refl Bool true)
   let q411 := Cash.Proof.leaf ⟨0, 1, 15⟩ q268
   let q412 := Cash.Proof.leaf ⟨1, 0, 7⟩ q404
   have q413 := Cash.Proof.mulL _ _ _ _ _ _ q409 q410 (@Cash.Proof.aj (Obj.El q2) q5 q411 q412)
   have q414 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q408)) q413
   have q416 := @Cash.Proof.cLeaf (Obj.El q2) q5 q354 (⟨0, 1, 255⟩) (⟨1, 0, 255⟩) rfl
   have q417 := Cash.Proof.left0 _ _ _ _ _ q416 (@Cash.Proof.azl (Obj.El q2) q5 q60)
   let q418 := Cash.Proof.node q15 (Cash.Proof.leaf ⟨1, 0, 127⟩ q236)
   have q419 := Cash.Proof.left1 _ _ _ _ _ q417 (@Cash.Proof.aj (Obj.El q2) q5 q418 q60)
   let q420 := Cash.Proof.node q418 q60
   have q421 := Cash.Proof.right0 _ _ _ _ _ q419 (@Cash.Proof.aj (Obj.El q2) q5 q420 q412)
   let q422 := Cash.Proof.node q411 q345
   have q423 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.leaf ⟨0, 1, 255⟩ q370) q422
   have q424 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Obj.El q2) q5 q345 q411) q423
   have q425 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 255⟩ q370) q422) (Cash.Proof.node q420 q412)
   let q428 := Cash.Proof.node q60 (Cash.Proof.node q254 (Cash.Proof.leaf ⟨0, 1, 0⟩ q404))
   have q429 := @Cash.Proof.cLeaf (Obj.El q2) q5 q253 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q430 := @Cash.Proof.azl (Obj.El q2) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q404)
   have q431 := Cash.Proof.both _ _ _ _ _ _ _ q66 (Cash.Proof.left0 _ _ _ _ _ q429 q430) q430
   have q432 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q250 q12 q403 q191 (@Cash.Proof.ajs (Obj.El q2) q5 q254 q60) q431
   have q433 := @Cash.L.weaken (Obj.El q2) _ q189 1 3 rfl (Cash.L.refute _ _ q199)
   have q434 := @Cash.Proof.cLeaf (Obj.El q2) q5 q404 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q435 := @Cash.Proof.both (Obj.El q2) _ q254 (Cash.Proof.leaf ⟨0, 1, 0⟩ q404) (Cash.Proof.leaf ⟨0, 1, 0⟩ q253) (Cash.Proof.leaf ⟨1, 0, 0⟩ q404) Cash.Proof.z Cash.Proof.z Cash.Proof.z q257 q434 (@Cash.Proof.azl
     (Obj.El q2) q5 Cash.Proof.z)
   have q436 := Cash.Proof.both _ _ _ _ _ _ _ q125 q435 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q438 := fun (q427 : Cash.L.D q428 3) => Cash.L.orClash _ _ _ _ q432 q433 (Cash.L.negD _ _ _ q436 q427)
   have q439 := @Cash.L.unpackD (Obj.El q2) q5 q428 Cash.Proof.Kind.eq (Cash.L.refute _ _ q438)
   have q440 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q10) rfl
   have q441 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q253) rfl
   have q442 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q404) rfl
   let q443 := Cash.Proof.leaf ⟨1, 0, 7⟩ q253
   let q444 := Cash.Proof.leaf ⟨0, 1, 7⟩ q404
   have q445 := Cash.Proof.mulL _ _ _ _ _ _ q441 q442 (@Cash.Proof.aj (Obj.El q2) q5 q443 q444)
   let q446 := Cash.Proof.node q443 q444
   have q447 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.leaf ⟨1, 0, 7⟩ q10) q446
   have q448 := Cash.Proof.heqMul _ _ _ q439 (Cash.Proof.mulL _ _ _ _ _ _ q440 q445 q447)
   let q449 := Cash.Proof.pre bell 1 Cash.Proof.eps
   have q450 := @Cash.Proof.cLeaf (Obj.El q2) q5 q449 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q451 := Cash.Proof.both _ _ _ _ _ _ _ q375 q450 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q452 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ q371 _ (@Cash.Proof.normAtom (Obj.El q2) q5 (hlog z)) q393) (@Cash.Proof.ajs _ _ _ _))
     (And.right ztr)
   have q453 := @Cash.L.unpackD (Obj.El q2) q5 (Cash.Proof.node q371 (Cash.Proof.leaf ⟨0, 1, 0⟩ q449)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q451 (Cash.L.packD _ _ q452))
   have q454 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 255⟩) (⟨1, 0, 255⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q370) rfl
   have q455 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 255⟩) (⟨0, 1, 255⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q449) rfl
   have q456 := Cash.Proof.mulL _ _ _ _ _ _ q454 q455 (@Cash.Proof.aj _ _ _ _)
   have q457 := Cash.Proof.hadd _ _ _ _ _ q448 (Cash.Proof.heqMul _ _ _ q453 q456) (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ q446 _ _ _ (@Cash.Proof.aj _ _ q446 _) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
   have q458 := @Cash.Proof.hpos (Obj.El q2) q5 (⟨1, 0, 999⟩) rfl
   have q459 := @Cash.Proof.cLeaf (Obj.El q2) q5 q39 (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
   have q460 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q5 q39) rfl
   have q461 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Obj.El q2) q5 1000) (Cash.Proof.powDouble _ _ _ _ q36 q38) q460
   have q462 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 bell) (Cash.Proof.normNeg _ _ _ q461 q459) (@Cash.Proof.ajs _ _ _ _)
   have q463 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q462 this
   have q464 := @Cash.Proof.cLeaf (Obj.El q2) q5 q39 (⟨0, 1000, 0⟩) (⟨1000, 0, 0⟩) rfl
   have q465 := Cash.Proof.both _ _ _ _ _ _ _ q464 q450 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q466 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q39) rfl
   have q467 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q449) rfl
   have q468 := Cash.Proof.mulL _ _ _ _ _ _ q466 q467 (@Cash.Proof.aj _ _ _ _)
   have q469 := Cash.L.posScaleD _ _ _ 6 q458 q468 (Cash.L.negD _ _ 5 q465 (Cash.L.packD _ _ q463))
   have q470 := @Cash.Proof.cLeaf (Obj.El q2) q5 q449 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
   have q471 := Cash.Proof.both _ _ _ _ _ _ _ q40 q470 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q472 := @Cash.L.unpackD (Obj.El q2) q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q39) (Cash.Proof.leaf ⟨1, 0, 999⟩ q449)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q471 q469)
   have q473 := @Cash.Proof.hpos (Obj.El q2) q5 (⟨125, 0, 31⟩) rfl
   have q474 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨125, 0, 31⟩) (⟨0, 125, 31⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q39) rfl
   have q475 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨125, 0, 31⟩) (⟨1, 0, 255⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q449) rfl
   have q476 := Cash.Proof.mulL _ _ _ _ _ _ q474 q475 (@Cash.Proof.aj _ _ _ _)
   let q477 := Cash.Proof.leaf ⟨1, 0, 255⟩ q370
   let q478 := Cash.Proof.leaf ⟨0, 125, 31⟩ q39
   have q479 := @Cash.Proof.cLeaf (Obj.El q2) q5 q449 (⟨0, 1, 255⟩) (⟨1, 0, 255⟩) rfl
   have q480 := @Cash.Proof.left1 (Obj.El q2) _ q446 (Cash.Proof.leaf ⟨0, 1, 255⟩ q449) (Cash.Proof.leaf ⟨1, 0, 255⟩ q449) Cash.Proof.z q446 q479 (@Cash.Proof.azr (Obj.El q2) q5 q446)
   have q481 := @Cash.Proof.left1 (Obj.El q2) _ (Cash.Proof.leaf ⟨1, 0, 7⟩ q10) (Cash.Proof.node q446 (Cash.Proof.leaf ⟨0, 1, 255⟩ q449)) (Cash.Proof.leaf ⟨1, 0, 255⟩ q449) q446 (Cash.Proof.node (Cash.Proof.leaf
     ⟨1, 0, 7⟩ q10) q446) q480 q447
   have q482 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.node q478 q477) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 7⟩ q10) q446)
   have q483 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Obj.El q2) q5 q477 q478) q481 q482
   have q484 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q457 (Cash.Proof.hmul _ _ _ _ _ q472 q473 q476) q483
   have q485 := Cash.Proof.both _ _ _ _ _ _ _ q66 q48 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q486 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub _ _ _ _ _ q170 _ q44 (@Cash.Proof.normNeg _ _ _ q60 q170 (@Cash.Proof.normAtom (Obj.El q2) q5 (hlog q3)) q125) (@Cash.Proof.ajs _ _ _ q170)) (And.right
     (And.right (Cash.L.HRules.inv s)))
   have q487 := @Cash.L.unpackD (Obj.El q2) q5 (Cash.Proof.node q60 (Cash.Proof.leaf ⟨1, 0, 0⟩ q42)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q485 (Cash.L.packD _ _ q486))
   have q488 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 125, 31⟩) (⟨0, 125, 31⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q10) rfl
   have q489 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 125, 31⟩) (⟨0, 125, 31⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q42) rfl
   have q490 := Cash.Proof.mulL _ _ _ _ _ _ q488 q489 (@Cash.Proof.aj _ _ _ _)
   let q492 := Cash.Proof.leaf ⟨1, 0, 0⟩ q279
   let q493 := Cash.Proof.node q492 (Cash.Proof.node q170 (Cash.Proof.leaf ⟨0, 1, 0⟩ q295))
   have q494 := @Cash.Proof.cLeaf (Obj.El q2) q5 q295 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q495 := Cash.Proof.both _ _ _ _ _ _ _ q66 q494 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q496 := Cash.Proof.left1 _ _ _ _ _ q495 (@Cash.Proof.azr (Obj.El q2) q5 q492)
   have q497 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q291 q12 q278 q79 (@Cash.Proof.ajs (Obj.El q2) q5 q296 q60) q496
   have q498 := @Cash.L.weaken (Obj.El q2) _ q77 1 3 rfl (Cash.L.refute _ _ q119)
   have q499 := fun (q491 : Cash.L.D q493 3) => Cash.L.orClash _ _ _ _ q497 q498 q491
   have q500 := @Cash.L.unpackD (Obj.El q2) q5 q493 Cash.Proof.Kind.eq (Cash.L.refute _ _ q499)
   have q501 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q279) rfl
   have q502 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q10) rfl
   have q503 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q295) rfl
   have q504 := Cash.Proof.mulL _ _ _ _ _ _ q502 q503 (@Cash.Proof.aj _ _ _ _)
   let q505 := Cash.Proof.leaf ⟨0, 1, 1⟩ q279
   let q506 := Cash.Proof.leaf ⟨1, 0, 1⟩ q295
   have q507 := @Cash.Proof.aj (Obj.El q2) q5 q505 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q10) q506)
   have q508 := Cash.Proof.heqMul _ _ _ q500 (Cash.Proof.mulL _ _ _ _ _ _ q501 q504 q507)
   have q509 := @Cash.Proof.aLeaf (Obj.El q2) q5 q10 (⟨0, 125, 31⟩) (⟨1, 0, 1⟩) (⟨0, 109, 31⟩) rfl
   have q510 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.leaf ⟨0, 125, 31⟩ q42) q506
   let q511 := Cash.Proof.leaf ⟨0, 109, 31⟩ q10
   let q512 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 125, 31⟩ q42) q506
   have q513 := Cash.Proof.both _ _ _ _ _ _ _ q509 q510 (@Cash.Proof.aj (Obj.El q2) q5 q511 q512)
   have q514 := @Cash.Proof.aj (Obj.El q2) q5 q505 (Cash.Proof.node q511 q512)
   have q515 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q487 q490) q508 (Cash.Proof.right1 _ _ _ _ _ q513 q514)
   let q516 := Cash.Proof.node q477 q505
   have q517 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q5 q477 q505) (@Cash.Proof.aj (Obj.El q2) q5 q478 q516)
   have q518 := @Cash.Proof.aLeaf (Obj.El q2) q5 q10 (⟨1, 0, 7⟩) (⟨0, 109, 31⟩) (⟨0, 105, 31⟩) rfl
   let q519 := Cash.Proof.leaf ⟨0, 105, 31⟩ q10
   let q520 := Cash.Proof.node q446 q512
   have q521 := Cash.Proof.both _ _ _ _ _ _ _ q518 (@Cash.Proof.aj (Obj.El q2) q5 q446 q512) (@Cash.Proof.aj (Obj.El q2) q5 q519 q520)
   have q522 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.node q478 q516) (Cash.Proof.node q519 q520)
   have q523 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q484 q515 (Cash.Proof.both _ _ _ _ _ _ _ q517 q521 q522)
   have q524 := @Cash.Proof.cLeaf (Obj.El q2) q5 q370 (⟨0, 1, 255⟩) (⟨1, 0, 255⟩) rfl
   let q525 := Cash.Proof.node q411 q505
   have q526 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q5 q411 q505) (@Cash.Proof.aj (Obj.El q2) q5 q525 q345)
   let q527 := Cash.Proof.node q525 q345
   have q528 := Cash.Proof.both _ _ _ _ _ _ _ q524 q526 (@Cash.Proof.azl (Obj.El q2) q5 q527)
   have q529 := Cash.Proof.right1 _ _ _ _ _ q528 (@Cash.Proof.aj (Obj.El q2) q5 q478 q527)
   have q530 := @Cash.Proof.aLeaf (Obj.El q2) q5 q10 (⟨1, 0, 0⟩) (⟨0, 105, 31⟩) (⟨0, 73, 31⟩) rfl
   let q531 := Cash.Proof.leaf ⟨0, 73, 31⟩ q10
   have q532 := Cash.Proof.left1 _ _ _ _ _ q530 (@Cash.Proof.aj (Obj.El q2) q5 q418 q531)
   have q533 := @Cash.Proof.cLeaf (Obj.El q2) q5 q404 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
   have q534 := @Cash.Proof.right1 (Obj.El q2) _ q443 q444 q412 Cash.Proof.z q443 q533 (@Cash.Proof.azr (Obj.El q2) q5 q443)
   have q535 := @Cash.Proof.right0 (Obj.El q2) _ q446 q512 q412 q443 (Cash.Proof.node q443 q512) q534 (@Cash.Proof.aj (Obj.El q2) q5 q443 q512)
   have q536 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.node q418 q531) (Cash.Proof.node q443 q512)
   have q537 := Cash.Proof.both _ _ _ _ _ _ _ q529 (Cash.Proof.both _ _ _ _ _ _ _ q532 q535 q536) (@Cash.Proof.aj _ _ _ _)
   have q539 := @Cash.Proof.cLeaf (Obj.El q2) q5 q39 (⟨125, 0, 31⟩) (⟨0, 125, 31⟩) rfl
   have q540 := @Cash.Proof.cLeaf (Obj.El q2) q5 q268 (⟨1, 0, 15⟩) (⟨0, 1, 15⟩) rfl
   have q541 := @Cash.Proof.cLeaf (Obj.El q2) q5 q279 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q542 := @Cash.Proof.both (Obj.El q2) _ q275 q286 q411 q505 Cash.Proof.z Cash.Proof.z Cash.Proof.z q540 q541 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q543 := @Cash.Proof.cLeaf (Obj.El q2) q5 q292 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q544 := @Cash.Proof.both (Obj.El q2) _ (Cash.Proof.node q275 q286) q303 q525 q345 Cash.Proof.z Cash.Proof.z Cash.Proof.z q542 q543 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q545 := Cash.Proof.both _ _ _ _ _ _ _ q539 q544 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q546 := @Cash.Proof.cLeaf (Obj.El q2) q5 q253 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
   have q547 := @Cash.Proof.cLeaf (Obj.El q2) q5 q42 (⟨125, 0, 31⟩) (⟨0, 125, 31⟩) rfl
   have q548 := @Cash.Proof.cLeaf (Obj.El q2) q5 q295 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q549 := Cash.Proof.both _ _ _ _ _ _ _ q547 q548 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q550 := Cash.Proof.both _ _ _ _ _ _ _ q546 q549 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
   have q551 := @Cash.Proof.aLeaf (Obj.El q2) q5 q10 (⟨9, 0, 31⟩) (⟨0, 73, 31⟩) (⟨0, 2, 0⟩) rfl
   have q552 := @Cash.Proof.cLeaf (Obj.El q2) q5 q236 (⟨0, 1, 127⟩) (⟨1, 0, 127⟩) rfl
   have q553 := Cash.Proof.right1 _ _ _ _ _ q552 (@Cash.Proof.azr (Obj.El q2) q5 q15)
   have q554 := @Cash.Proof.aj (Obj.El q2) q5 q15 (Cash.Proof.leaf ⟨0, 2, 0⟩ q10)
   have q555 := @Cash.Proof.azr (Obj.El q2) q5 (Cash.Proof.node q15 (Cash.Proof.leaf ⟨0, 2, 0⟩ q10))
   have q556 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q553 q551 q554) q550 q555
   have q557 := Cash.Proof.both _ _ _ _ _ _ _ q545 q556 (@Cash.Proof.azl _ _ _)
   have q560 := fun (q1 : (¬q3 ^ 1000 ≤ z :)) => have q392 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q391 (Cash.Proof.negLE _ _ _ q1) :); have q397 := (fun (q369 : Cash.L.D (Cash.Proof.node q371 (Cash.Proof.leaf ⟨0, 1, 0⟩ q354)) 5) =>
     Cash.L.OrderBox.conflict _ _ _ _ _ _ q352 q372 q374 q376 _ 1 1 6 (@Cash.L.topD (Obj.El q2) q5 q351) (Cash.L.packD _ _ q379) (Cash.L.packD _ _ q392) (Cash.L.negD _ _ _ q395 q369) (@Eq.refl Bool true) :); have q398 := (@Cash.L.unpackD
     (Obj.El q2) q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q370) q355) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q395 (Cash.L.refute _ _ q397)) :); have q415 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _
     (Cash.Proof.hmul _ _ _ _ _ q398 q399 q402) q414 (@Cash.Proof.both _ _ _ _ q411 q412 _ _ _ (@Cash.Proof.aj _ _ _ q411) (@Cash.Proof.aj _ _ _ q412) (@Cash.Proof.aj _ _ _ _)) :);
     have q426 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q368 q415 (Cash.Proof.both _ _ _ _ _ _ _ q424 q421 q425) :); have q538 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q426 q523 q537 :);
     have q558 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q331 q538 q557 :); have q559 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q22 q558 (@Cash.Proof.both _ _ q20 _ q15 _ _ _ _ q334 (@Cash.Proof.cLeaf _ _ q10 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q559 :)
   exact Classical.byContradiction q560)

theorem z_M : z ≤ M := by
  have : bell ≤ bell^20 := by (set_option backward.isDefEq.respectTransparency false in
                               let q2 := bell ^ 20
                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                               have q7 := fun (q3 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                               have q8 := Tropic.spot_intro q5 ({ base := 81, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Ej 20) (Tropic.fork q5 2 (fun h => q2) fun h => Tropic.Op.sub q5 (Ej 20) q2) }) 0
                                 (Tropic.Step.one q5) 81 rfl rfl
                               have q9 := Tropic.Mag.ofUnit _ _ (Ej 0) _ (Tropic.Mag.ofOne _ _ _ q8)
                               have q10 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 20 rfl)
                               have q11 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 20) (Tropic.Step.one q5)) (@Iff.refl _) q10
                               have q12 := Tropic.spot_intro q5 ({ base := 81, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Ej 20) (Tropic.fork q5 2 (fun h => q2) fun h => Tropic.Op.sub q5
                                 (Ej 20) q2) }) 1 (Ej 20) 81 rfl rfl
                               have q13 := Tropic.spot_intro q5 ({ base := 81, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Ej 20) (Tropic.fork q5 2 (fun h => q2) fun h => Tropic.Op.sub q5
                                 (Ej 20) q2) }) 2 q2 81 rfl rfl
                               have q14 := Tropic.Mag.ofPow _ _ _ _ q12 _ _ q13 _ (@Eq.refl (Obj.El (fixed ℝ)) q2) (Tropic.Step.cmp_z _ _ _ _ q11)
                               have q15 := Tropic.Mag.ofUnit _ _ (Ej 0) _ (Tropic.Mag.negUnit _ _ _ q14)
                               have q16 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q9 19) _ q15
                               have q18 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 81 rfl rfl) q2 _ q13 _ _ q12 (@Tropic.Op.subRow q5 _ q2)))
                               have q22 := Tropic.spot_intro q5 ({ base := 81, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Ej 20) (Tropic.fork q5 2 (fun h => q2) fun h => Tropic.Op.sub q5
                                 (Ej 20) q2) }) 3 (Tropic.Op.sub q5 (Ej 20) q2) 81 rfl rfl
                               have q27 := fun (q25 : Tropic.Good q5 true true q2) => Tropic.Step.cmp_z _ _ _ _ q11 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q2 19 (@Eq.refl (Obj.El (fixed ℝ)) q2)) (@Tropic.Step.sign_zero q5 q2
                                 (@Tropic.Step.pow_even q5 _ q2 10 (@Eq.refl (Obj.El (fixed ℝ)) q2)) q25))
                               have q33 := fun (q31 : Tropic.Good q5 false false q2) => Tropic.Step.cmp_z _ _ _ _ q11 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q2 19 (@Eq.refl (Obj.El (fixed ℝ)) q2)) q31)
                               have q36 := Tropic.checked q5 ({ base := 81, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Ej 20) (Tropic.fork q5 2 (fun h => q2) fun h => Tropic.Op.sub q5 (Ej 20) q2) })
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                 (Nat.pow 81 0)) 19) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 81 1)) 20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 2)))))) (Tropic.Pack.plus (Tropic.Pack.times
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 0)))) 18) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 81 2))))))) 81 rfl rfl
                               have q38 := fun (q1 : ¬bell ≤ q2) => have q21 := (fun (q19 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 (Ej 20) q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q2) (@Tropic.Step.sign_cover q5 _ q19)) :);
                                 have q23 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q22 (Classical.byContradiction q21) :); have q29 := (fun (q17 : ¬Tropic.Promo q5 true q2 (Ej 20)) => have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 81 1))) (@Tropic.Lin.ofNotPromo q5 _ q2 _ _ _ q12 q17) (Tropic.Pack.spot (Nat.pow 81 3)) q23 :); (Tropic.Lin.finish q5
                                 ({ base := 81, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Ej 20) (Tropic.fork q5 2 (fun h => q2) fun h => Tropic.Op.sub q5 (Ej 20) q2) }) true q2 true (Tropic.Pack.spot
                                 (Nat.pow 81 2)) q13 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 81 3)) (Tropic.Pack.spot (Nat.pow 81 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 81 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 81 1))) (Tropic.Pack.spot (Nat.pow 81 3)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q24) 0
                                 (@Tropic.checked q5 _ _ 81 rfl rfl) q27 :) :); have q30 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q29) :); have q34 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ q13 _ _ q12 q30 q33
                                 (Tropic.Mag.twoMark q5 (Ej 0)) :); have q35 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ _ _ (@Tropic.Mag.strong q5 _ _ _ _ _ q8 _ _ q12 q11 q7) 18) _ q34 :);
                                 have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q12 q11 q7 _ (Tropic.Mag.plus _ _ _ _ q16 _ q35) q36 :); (Tropic.Mag.finish _ _ q37 :)
                               exact Classical.byContradiction q38)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := fixed ℝ
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q3 }
   have q5 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 bell)
   have q6 := Cash.Proof.preB bell _ _ _ 1 1 (@Cash.Proof.epsL (Obj.El q2) q4 Cash.Proof.eps)
   have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
   have q8 := Cash.Proof.preB bell _ _ _ 2 2 (@Cash.Proof.epsL (Obj.El q2) q4 Cash.Proof.eps)
   have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
   have q10 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q5 q7) q9
   have q11 := Cash.Proof.preB bell _ _ _ 4 1 (@Cash.Proof.epsL (Obj.El q2) q4 Cash.Proof.eps)
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
   have q13 := Cash.Proof.powSucc _ _ _ _ _ q10 (@Cash.Proof.normAtom (Obj.El q2) q4 bell) q12
   have q14 := Cash.Proof.preB bell _ _ _ 5 5 (@Cash.Proof.epsL (Obj.El q2) q4 Cash.Proof.eps)
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
   have q16 := Cash.Proof.preB bell _ _ _ 10 10 (@Cash.Proof.epsL (Obj.El q2) q4 Cash.Proof.eps)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
   have q18 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q13 q15) q17
   let q19 := Cash.Proof.pre (hlog M) 1 Cash.Proof.eps
   have q20 := @Cash.Proof.cLeaf (Obj.El q2) q4 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (hlog M)) q20
   have q22 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre bell 20 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q19)
   have q23 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q18 q21 q22) (And.right Mtr)
   have q24 := @Cash.Proof.epsR (Obj.El q2) q4 (Cash.Proof.pre bell 20 Cash.Proof.eps)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q24 rfl
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q19) rfl
   have q27 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre bell 20 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q19)
   have q28 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q23)) (Cash.Proof.mulL _ _ _ _ _ _ q25 q26 q27)
   let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (hlog z) 1 Cash.Proof.eps)
   let q31 := Cash.Proof.node q30 (Cash.Proof.leaf ⟨0, 1, 0⟩ q19)
   have q32 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 M) (@Cash.Proof.normAtom (Obj.El q2) q4 (hlog M))
   have q33 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 z) (@Cash.Proof.normAtom (Obj.El q2) q4 (hlog z))
   have q34 := @Cash.Proof.cLeaf (Obj.El q2) q4 (Cash.Proof.pre z 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q35 := @Cash.Proof.azl (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre M 1 Cash.Proof.eps))
   have q36 := @Cash.Proof.cLeaf (Obj.El q2) q4 (Cash.Proof.pre (hlog z) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q37 := @Cash.Proof.azl (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19)
   have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q4) (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
   have q39 := @Cash.Proof.azr (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre M 1 Cash.Proof.eps))
   have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 M) q38 q39
   have q41 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q40 (And.left Mtr)
   have q42 := @Cash.L.topD (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre z 1 Cash.Proof.eps))
   have q43 := @Cash.Proof.cLeaf (Obj.El q2) q4 (Cash.Proof.pre z 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q44 := @Cash.Proof.cLeaf (Obj.El q2) q4 (Cash.Proof.pre M 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q45 := Cash.Proof.both _ _ _ _ _ _ _ q43 q44 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
   have q46 := @Cash.Proof.cLeaf (Obj.El q2) q4 (Cash.Proof.pre M 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 M) q46
   have q48 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre z 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre M 1 Cash.Proof.eps))
   have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 z) q47 q48
   have q54 := @Cash.Proof.cLeaf (Obj.El q2) q4 (Cash.Proof.pre bell 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q55 := Cash.Proof.both _ _ _ _ _ _ _ q36 q54 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
   have q56 := @Cash.Proof.cLeaf (Obj.El q2) q4 (Cash.Proof.pre (hlog z) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (hlog z)) q56
   have q58 := @Cash.Proof.ajs (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre bell 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog z) 1 Cash.Proof.eps))
   have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 bell) q57 q58
   have q60 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q59 (And.right ztr)
   have q61 := @Cash.L.unpackD (Obj.El q2) q4 (Cash.Proof.node q30 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre bell 1 Cash.Proof.eps))) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q55 (Cash.L.packD _ _ q60))
   have q62 := @Cash.Proof.epsR (Obj.El q2) q4 (Cash.Proof.pre (hlog z) 1 Cash.Proof.eps)
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q62 rfl
   have q64 := @Cash.Proof.epsR (Obj.El q2) q4 (Cash.Proof.pre bell 1 Cash.Proof.eps)
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q64 rfl
   have q66 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog z) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre bell 1 Cash.Proof.eps))
   have q67 := Cash.Proof.heqMul _ _ _ q61 (Cash.Proof.mulL _ _ _ _ _ _ q63 q65 q66)
   have q68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ q18 (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 bell) q54) (@Cash.Proof.aj _ _ _ _)) this
   have q69 := Cash.Proof.hadd _ _ _ _ _ q67 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q68)) (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs _ _ _ _) q54 (@Cash.Proof.azr _ _ _))
   have q71 := @Cash.Proof.cLeaf (Obj.El q2) q4 (Cash.Proof.pre bell 20 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q72 := Cash.Proof.both _ _ _ _ _ _ _ q71 q20 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
   have q74 := fun (q1 : ¬z ≤ M) => have q50 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q49 (Cash.Proof.negLE _ _ _ q1) :); have q52 := (fun (q29 : Cash.L.D q31 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q32 q33
     (Cash.Proof.left0 _ _ _ _ _ q34 q35) (Cash.Proof.left0 _ _ _ _ _ q36 q37) 1 _ 2 5 (Cash.L.packD _ _ q41) q42 (Cash.L.negD _ _ 1 q45 (Cash.L.packD _ _ q50)) (@Cash.L.negD _ _ q31 _ 6 (@Cash.Proof.both _ _ q30 _ _ _ _ _ _
     (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.cLeaf _ _ q19 _ _ rfl) (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)) q29) rfl :); have q53 := (@Cash.L.unpackD (Obj.El q2) q4 q31 Cash.Proof.Kind.gt (Cash.L.refute _ _ q52) :);
     have q70 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q53 q69 (@Cash.Proof.left0 _ _ q30 _ _ _ _ (@Cash.Proof.right1 _ _ _ _ q30 _ _ q56 (@Cash.Proof.azr _ _ _)) q22) :);
     have q73 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q28 q70 q72 :); (Cash.Proof.hfalse q73 :)
   exact Classical.byContradiction q74)

theorem M_eps : M^(100000 * d) ≤ eps⁻¹ := by
  have : (100000 * (d : ℝˢ)) * bell^20 ≤ bell^30 := by (set_option backward.isDefEq.respectTransparency false in
                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99998)
                                                        let q3 : (Hy ℝ) := hnatCast d
                                                        let q4 := 100000 * q3
                                                        let q5 := q4 * bell ^ 20
                                                        let q6 := bell ^ 30
                                                        have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                        let q10 := Tropic.Step.two q9
                                                        let q11 : (Hy ℝ) := hnatCast N0
                                                        let q12 : (Hy ℝ) := hnatCast Geo.n
                                                        have q15 := fun (q13 : Tropic.Good q9 false false (Tropic.Step.one q9)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q13)
                                                        let q16 := Ej 0
                                                        let q17 := q12 ^ 1048576
                                                        let q18 : (Tropic.Basis q9) := { base := 53342359, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => Tropic.Op.sub q9 q11 (q12 ^ 128)) fun h =>
                                                                                           q12 ^ 128) (Tropic.fork q9 2 (fun h => q11) (Tropic.fork q9 3 (fun h => Tropic.Step.one q9) fun h => Ej 20))) (Tropic.fork q9 7 (Tropic.fork q9 5
                                                                                           (fun h => bell ^ 20) (Tropic.fork q9 6 (fun h => q4) fun h => q5)) (Tropic.fork q9 8 (fun h => q6) (Tropic.fork q9 9 (fun h => q11 ^ 200) fun h =>
                                                                                           Tropic.Step.cost q9 q16)))) (Tropic.fork q9 15 (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q16) fun h => q12) (Tropic.fork q9 13 (fun h => q17)
                                                          (Tropic.fork q9 14 (fun h => q3) fun h => Tropic.Op.sub q9 q5 q6))) (Tropic.fork q9 18 (Tropic.fork q9 16 (fun h => Tropic.Op.sub q9 q3 (hnatCast Geo.ballast)) (Tropic.fork q9 17
                                                          (fun h => hnatCast Geo.ballast) fun h => Tropic.Op.sub q9 (hnatCast Geo.ballast) (q11 ^ 200))) (Tropic.fork q9 19 (fun h => Tropic.Op.sub q9 q16 (Q 510000000)) (Tropic.fork q9 20
                                                          (fun h => Q 510000000) fun h => Tropic.Op.sub q9 q17 (Q 510000000))))) }
                                                        have q19 := Tropic.spot_intro q9 q18 3 (Tropic.Step.one q9) 53342359 rfl rfl
                                                        have q20 := Tropic.Mag.ofUnit _ _ q16 _ (Tropic.Mag.ofOne _ _ _ q19)
                                                        have q21 := Tropic.spot_intro q9 q18 4 (Ej 20) 53342359 rfl rfl
                                                        have q22 := Tropic.spot_intro q9 q18 5 (bell ^ 20 :) 53342359 rfl rfl
                                                        have q23 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 20 rfl)
                                                        have q24 := @Iff.mp _ (¬Tropic.Cmp q9 q16 (Ej 20) (Tropic.Step.one q9)) (@Iff.refl _) q23
                                                        have q25 := Tropic.Mag.ofPow _ _ _ _ q21 _ _ q22 _ rfl (Tropic.Step.cmp_z _ _ _ _ q24)
                                                        have q26 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q25) 1024
                                                        have q28 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 15 _ 53342359 rfl rfl) q6 _
                                                          (Tropic.spot_intro q9 q18 8 q6 53342359 rfl rfl) q5 _ (Tropic.spot_intro q9 q18 7 q5 53342359 rfl rfl) (@Tropic.Op.subRow q9 q5 q6)))
                                                        have q37 := fun (q35 : Tropic.Good q9 true true q6) => Tropic.Step.cmp_z _ _ _ _ q24 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 _ q6 29 rfl) (@Tropic.Step.sign_zero q9 q6
                                                          (@Tropic.Step.pow_even q9 _ q6 15 rfl) q35))
                                                        have q43 := fun (q41 : Tropic.Good q9 false false q6) => Tropic.Step.cmp_z _ _ _ _ q24 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 _ q6 29 rfl) q41)
                                                        have q47 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q9 q18 q16 _ (@Tropic.Mag.negUnit q9 q18 _ (@Tropic.Mag.ofPow q9 q18 _ _ q21 q6 _
                                                          (Tropic.spot_intro q9 q18 8 q6 53342359 rfl rfl) 30 rfl (Tropic.Step.cmp_z _ _ _ _ q24)))) 1024
                                                        have q48 := Tropic.spot_intro q9 q18 9 (q11 ^ 200 :) 53342359 rfl rfl
                                                        have q51 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 16 _ 53342359 rfl rfl) _ _
                                                          (@Tropic.spot_intro q9 q18 17 _ 53342359 rfl rfl) q3 _ (Tropic.spot_intro q9 q18 14 q3 53342359 rfl rfl) (@Tropic.Op.subRow q9 q3 _)) _ (@Tropic.Lin.radd q9 q18 _ _
                                                          (@Tropic.spot_intro q9 q18 18 _ 53342359 rfl rfl) _ _ q48 _ _ (@Tropic.spot_intro q9 q18 17 _ 53342359 rfl rfl) (@Tropic.Op.subRow q9 _ _)))
                                                        have q52 := Tropic.spot_intro q9 q18 16 (Tropic.Op.sub q9 q3 (hnatCast Geo.ballast)) 53342359 rfl rfl
                                                        have q53 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q3 _) dtr)
                                                        have q54 := Tropic.Lin.plus _ _ _ _ _ q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 16))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q52 q53)
                                                        have q55 := Tropic.spot_intro q9 q18 18 (Tropic.Op.sub q9 (hnatCast Geo.ballast) (q11 ^ 200) :) 53342359 rfl rfl
                                                        have q56 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q9 _ _) Geo.ballast_trigger)
                                                        have q60 := Tropic.Op.scaleMul q9 100000 q3 q4 1 100000 rfl (Tropic.Op.castRow q9 100000)
                                                        have q61 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q18 6 q4 53342359 rfl rfl) _ _ (Tropic.spot_intro q9 q18 14 q3 53342359 rfl rfl) _ _ q60
                                                        have q62 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzNeg _ _ _ q61)
                                                        have q66 := Tropic.Step.pow_even q9 (Ej 20) (bell ^ 20 :) 10 rfl
                                                        have q85 := Tropic.spot_intro q9 q18 10 (Tropic.Step.cost q9 q16) 53342359 rfl rfl
                                                        have q86 := Tropic.Mag.marked _ _ _ _ _ q85 (Tropic.Mag.rootMark q9 q16)
                                                        have q88 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 19 _ 53342359 rfl rfl) _ _
                                                          (@Tropic.spot_intro q9 q18 20 _ 53342359 rfl rfl) q16 _ (Tropic.spot_intro q9 q18 11 q16 53342359 rfl rfl) (@Tropic.Op.subRow q9 q16 _))) _ (@Tropic.Lin.radd q9 q18 _ _
                                                          (@Tropic.spot_intro q9 q18 21 _ 53342359 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 20 _ 53342359 rfl rfl) q17 _ (Tropic.spot_intro q9 q18 13 q17 53342359 rfl rfl)
                                                          (@Tropic.Op.subRow q9 q17 _))
                                                        have q91 := @Iff.mp _ (Tropic.Good q9 false false (Tropic.Op.sub q9 q16 (Q 510000000))) (Tropic.Op.eqSub q9 q16 (Q 510000000)) (And.left (And.right (Ej_trigger 0)))
                                                        have q92 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q9 q18 19 _ 53342359 rfl rfl) (Tropic.Step.of_zero _ _ false q91)
                                                        have q93 := Tropic.spot_intro q9 q18 21 (Tropic.Op.sub q9 q17 (Q 510000000)) 53342359 rfl rfl
                                                        have q94 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q17 _) (@And.right _ _ Geo.n_trigger))
                                                        have q95 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 53342359 19)) q92 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 21))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q93 q94)
                                                        have q99 := fun (q96 : Tropic.Good q9 true true q17) => have q97 := (Tropic.Step.of_zero q9 q12 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 q12 q17 1048575 rfl)
                                                          (@Tropic.Step.sign_zero q9 q17 (@Tropic.Step.pow_even q9 q12 q17 524288 rfl) q96)) :);
                                                          (@Iff.mp (0 < q12) (¬Tropic.Good q9 true true q12) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q12) (@And.left _ _ Geo.n_trigger) q97 :)
                                                        have q101 := fun (q87 : ¬Tropic.Promo q9 true q17 q16) => have q89 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q18 11 q16 53342359 rfl rfl) q87 :);
                                                          have q90 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q88) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 11))) q89 :);
                                                          (Tropic.Lin.finish q9 q18 true q17 true (Tropic.Pack.spot (Nat.pow 53342359 13)) (Tropic.spot_intro q9 q18 13 q17 53342359 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53342359 19)) (Tropic.Pack.spot (Nat.pow 53342359 20))) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 53342359 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53342359 21)) (Tropic.Pack.spot (Nat.pow 53342359 20)))
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 13))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 11)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                             (Nat.pow 53342359 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 21))))) (Tropic.Lin.plus _ _ _ _ _ q90 _ q95) 0 (@Tropic.checked q9 q18 _ 53342359 rfl rfl) q99 :)
                                                        have q102 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q101)
                                                        have q106 := fun (q103 : Tropic.Good q9 false false q17) => have q104 := (Tropic.Step.of_zero q9 q12 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 q12 q17 1048575 rfl) q103) :);
                                                          (@Iff.mp (0 < q12) (¬Tropic.Good q9 true true q12) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q12) (@And.left _ _ Geo.n_trigger) q104 :)
                                                        have q107 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q18 11 q16 53342359 rfl rfl) _ _ q85 (Tropic.Step.cost_lb q9 q16) (Tropic.Step.cmp_link _ q10 _ _ q102 q106)
                                                          (Tropic.Mag.twoMark q9 q16)
                                                        have q108 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q86 25) _ (Tropic.Mag.times _ _ _ _ q107 25)
                                                        have q110 := Tropic.spot_intro q9 q18 1 (q12 ^ 128 :) 53342359 rfl rfl
                                                        have q113 := fun (q111 : Tropic.Good q9 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q9 true true q12) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q12)
                                                          (@And.left _ _ Geo.n_trigger) (Tropic.Step.of_zero q9 q12 true q111)
                                                        have q114 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q9 q18 12 q12 53342359 rfl rfl) _ _ q110 _ rfl q113
                                                        have q115 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q114) 204800
                                                        have q116 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q9 q18 q16 _ (@Tropic.Mag.negUnit q9 q18 _ (@Tropic.Mag.ofPow q9 q18 q12 _
                                                          (Tropic.spot_intro q9 q18 12 q12 53342359 rfl rfl) q17 _ (Tropic.spot_intro q9 q18 13 q17 53342359 rfl rfl) 1048576 rfl q113))) 25
                                                        have q120 := Tropic.checked q9 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53342359 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 3))))
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53342359 3)) 10240) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53342359 4)) 20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 5)))) 1024) (Tropic.Pack.times (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53342359 6)) (Tropic.Pack.spot (Nat.pow 53342359 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 7)))) 1024)))
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53342359 4)) 30) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 53342359 8))))) 1024) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53342359 2)) 200) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 53342359 9)))) 1024)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 10))) 25) (Tropic.Pack.times
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53342359 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 11)))) 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53342359 12)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 1)))) 204800)
                                                          (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53342359 12)) 1048576) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 53342359 13))))) 25)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53342359 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 53342359 3)))) 10239) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53342359 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 8)))) 1024)))
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53342359 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 6)))) 1024)
                                                          (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53342359 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 14)))) 1024)) (Tropic.Pack.plus (Tropic.Pack.times
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53342359 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 13)))) 25) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                          (Nat.pow 53342359 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 2)))) 204800)))))) 53342359 rfl rfl
                                                        have q123 := Tropic.spot_intro q9 q18 0 (Tropic.Op.sub q9 q11 (q12 ^ 128) :) 53342359 rfl rfl
                                                        have q124 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q11 _) Geo.N0_trigger)
                                                        have q126 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.radd q9 q18 _ _ q123 _ _ q110 q11 _ (Tropic.spot_intro q9 q18 2 q11 53342359 rfl rfl) (@Tropic.Op.subRow q9 q11 _))
                                                        have q131 := fun (q1 : ¬q5 ≤ q6) => have q32 := (fun (q30 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q5 q6)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q5 q6)
                                                          (@Tropic.Step.sign_cover q9 _ q30)) :); have q33 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q9 q18 15 _ 53342359 rfl rfl) (Classical.byContradiction q32) :);
                                                          have q39 := (fun (q27 : ¬Tropic.Promo q9 true q6 q5) => have q29 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q18 7 q5 53342359 rfl rfl) q27 :);
                                                          have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 7))) q29 (Tropic.Pack.spot (Nat.pow 53342359 15)) q33 :);
                                                          (Tropic.Lin.finish q9 q18 true q6 true (Tropic.Pack.spot (Nat.pow 53342359 8)) (Tropic.spot_intro q9 q18 8 q6 53342359 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53342359 15)) (Tropic.Pack.spot (Nat.pow 53342359 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 7))))) (Tropic.Pack.plus
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 7))) (Tropic.Pack.spot (Nat.pow 53342359 15)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q34) 0
                                                          (@Tropic.checked q9 q18 _ 53342359 rfl rfl) q37 :) :); have q40 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q39) :); have q44 := (Tropic.Mag.ofMul _ _ _ _
                                                          (Tropic.spot_intro q9 q18 6 q4 53342359 rfl rfl) _ _ q22 _ _ (Tropic.spot_intro q9 q18 7 q5 53342359 rfl rfl) rfl (Tropic.Step.cmp_link _ q10 _ _ q40 q43) :);
                                                          have q45 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q44) 1024 :); have q46 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q20 10240) _
                                                          (Tropic.Mag.plus _ _ _ _ q26 _ q45) :); have q69 := (fun (q65 : Tropic.Good q9 true true q4) => have q67 := (Tropic.Step.prod_sign q9 q4 (bell ^ 20 :) q5 rfl true false q65 q66 :);
                                                          (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q39) q67 :) :); have q71 := (fun (q59 : ¬Tropic.Cmp q9 q10 q4 q3) => have q63 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                          (Tropic.spot_intro q9 q18 14 q3 53342359 rfl rfl) q59 :); have q64 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 14))) q63 100000 :);
                                                          (Tropic.Lin.finish q9 q18 true q4 true (Tropic.Pack.spot (Nat.pow 53342359 6)) (Tropic.spot_intro q9 q18 6 q4 53342359 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53342359 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53342359 14)) 100000)))) (Tropic.Pack.times
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 14))) 100000)) (Tropic.Lin.plus _ _ _ _ _ q62 _ q64) 0 (@Tropic.checked q9 q18 _ 53342359 rfl rfl) q69 :) :); have q74 := (fun
                                                          (q72 : Tropic.Good q9 false false q4) => have q73 := (Tropic.Step.prod_left q9 q4 (bell ^ 20 :) q5 rfl q72 :); (Tropic.Step.cmp_link _ q10 _ _ q40 q43 q73 :) :); have q77 := (fun
                                                          (q58 : Tropic.Good q9 true true q3) => have q75 := (Tropic.Step.sign_zero q9 q3 (trop_hnatCast d) q58 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) q74 q75 :) :);
                                                          have q79 := (fun (q50 : (¬Tropic.Cmp q9 q10 q3 (q11 ^ 200) :)) => have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 9)))
                                                          (Tropic.Lin.ofSmall _ _ true _ true _ _ q48 q50) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 18))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q55 q56) :);
                                                          (Tropic.Lin.finish q9 q18 true q3 true (Tropic.Pack.spot (Nat.pow 53342359 14)) (Tropic.spot_intro q9 q18 14 q3 53342359 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53342359 16)) (Tropic.Pack.spot (Nat.pow 53342359 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 53342359 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53342359 18)) (Tropic.Pack.spot (Nat.pow 53342359 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 53342359 17))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 9))) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 53342359 18))))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q57) 0 (@Tropic.checked q9 q18 _ 53342359 rfl rfl) q77 :) :); have q80 := (Tropic.Step.cmp_link _ _ _ _
                                                          (Classical.byContradiction q71) q74 :); have q82 := (fun (q49 : Tropic.Good q9 false false q11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q79) q80 (@Iff.mpr _ _
                                                          (@Tropic.Step.pow_zero_link q9 q11 _ 199 rfl) q49) :); have q83 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q9 q18 2 q11 53342359 rfl rfl) _ _ q48 _ rfl q82 :);
                                                          have q84 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q83) 1024 :); have q109 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q47 _ q84) _ q108 :);
                                                          have q117 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q115 _ q116) _ (@Tropic.Mag.plus q9 q18 q16 _ (@Tropic.Mag.times q9 q18 q16 _
                                                          (@Tropic.Mag.strong q9 q18 q16 q16 _ _ q19 _ _ q21 q24 q15) 10239) _ (@Tropic.Mag.times q9 q18 q16 _ (@Tropic.Mag.weak q9 q18 q16 q10 q6 _
                                                          (Tropic.spot_intro q9 q18 8 q6 53342359 rfl rfl) q5 _ (Tropic.spot_intro q9 q18 7 q5 53342359 rfl rfl) q40 q43 (Tropic.Mag.twoMark q9 q16)) 1024)) :); have q122 := (fun
                                                          (q7 : (Tropic.Cmp q9 q10 q11 (q12 ^ 128) :)) => have q118 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q18 q16 _ (@Tropic.Mag.times q9 q18 q16 _
                                                          (@Tropic.Mag.weak q9 q18 q16 q10 q4 _ (Tropic.spot_intro q9 q18 6 q4 53342359 rfl rfl) q3 _ (Tropic.spot_intro q9 q18 14 q3 53342359 rfl rfl) (Classical.byContradiction q71) q74
                                                          (Tropic.Mag.twoMark q9 q16)) 1024) _ (@Tropic.Mag.times q9 q18 q16 _ (@Tropic.Mag.weak q9 q18 q16 q10 q3 _ (Tropic.spot_intro q9 q18 14 q3 53342359 rfl rfl) _ _ q48
                                                          (Classical.byContradiction q79) q80 (Tropic.Mag.twoMark q9 q16)) 1024)) _ (@Tropic.Mag.plus q9 q18 q16 _ (@Tropic.Mag.times q9 q18 q16 _ (@Tropic.Mag.weak q9 q18 q16 q10 q17 _
                                                          (Tropic.spot_intro q9 q18 13 q17 53342359 rfl rfl) q16 _ (Tropic.spot_intro q9 q18 11 q16 53342359 rfl rfl) q102 q106 (Tropic.Mag.twoMark q9 q16)) 25) _
                                                          (@Tropic.Mag.times q9 q18 q16 _ (@Tropic.Mag.weak q9 q18 q16 q10 q11 _ (Tropic.spot_intro q9 q18 2 q11 53342359 rfl rfl) _ _ q110 q7 q82 (Tropic.Mag.twoMark q9 q16)) 204800)) :);
                                                          have q119 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q46 _ q109) _ (Tropic.Mag.plus _ _ _ _ q117 _ q118) :);
                                                          have q121 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q21 q24 q15 _ q119 q120 :); (Tropic.Mag.finish _ _ q121 :) :); have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 53342359 1))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q110 q122) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 0)))
                                                          (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q123 q124) :); have q129 := (fun (q127 : Tropic.Good q9 true true q11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q79) q80
                                                          (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q9 q11 _ 199 rfl) (@Tropic.Step.sign_zero q9 q11 (@trop_hnatCast N0) q127)) :);
                                                          (Tropic.Lin.finish q9 q18 true q11 true (Tropic.Pack.spot (Nat.pow 53342359 2)) (@Tropic.spot_intro _ _ 2 _ 53342359 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 53342359 0)) (Tropic.Pack.spot (Nat.pow 53342359 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 53342359 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53342359 0))))) (Tropic.Lin.plus _ _ _ _ _ q126 _ q125) 0
                                                             (@Tropic.checked q9 q18 _ 53342359 rfl rfl) q129 :)
                                                        exact Classical.byContradiction q131)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := fixed ℝ
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99998)
   let q4 := M ^ (100000 * d)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q6 }
   let q8 := Cash.Proof.pre (hlog q4) 1 Cash.Proof.eps
   let q9 := Cash.Proof.pre (hlog eps⁻¹) 1 Cash.Proof.eps
   let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
   let q11 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) q10
   let q13 := Cash.Proof.pre eps⁻¹ 1 Cash.Proof.eps
   have q14 := And.right (@Cash.Rules.inv_rule (Obj.El q2) q7 eps)
   have q20 := @Cash.Proof.cLeaf (Obj.El q2) q7 (Cash.Proof.pre eps 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 eps) q20
   have q22 := @Cash.Proof.azl (Obj.El q2) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre eps 1 Cash.Proof.eps))
   have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q7) q21 q22
   have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q7) (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   have q26 := @Cash.Proof.azr (Obj.El q2) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre eps 1 Cash.Proof.eps))
   have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 eps) q25 q26
   have q28 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 (And.left epstr)
   have q30 := fun (q19 : eps ≤ 0) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 q19 :); have q29 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q24) (Cash.L.negD _ _ 1 q20 (Cash.L.packD _ _ q28)) :); (Cash.L.botD _ q29 :)
   have q31 := fun (q12 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) 6) => have q18 := (fun (q15 : 0 < eps⁻¹) => have q16 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.invOther _ _ _ _ _ _
     (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normAtom _ _ _)) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) q15 :);
     have q17 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q16) q12 :); (Cash.L.botD _ q17 :) :); (Or.elim (And.left (And.right q14)) q18 q30 :)
   have q32 := @Cash.Proof.cLeaf (Obj.El q2) q7 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 (eps⁻¹)) q32
   have q34 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
   have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q4) q33 q34
   have q40 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 bell)
   have q41 := Cash.Proof.preB bell _ _ _ 1 1 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
   have q43 := Cash.Proof.preB bell _ _ _ 2 2 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
   have q45 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q40 q42) q44
   have q46 := Cash.Proof.preB bell _ _ _ 4 1 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
   have q48 := Cash.Proof.powSucc _ _ _ _ _ q45 (@Cash.Proof.normAtom (Obj.El q2) q7 bell) q47
   have q49 := Cash.Proof.preB bell _ _ _ 5 5 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
   have q51 := Cash.Proof.preB bell _ _ _ 10 10 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
   have q53 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q48 q50) q52
   let q54 := Cash.Proof.pre (hlog M) 1 Cash.Proof.eps
   have q55 := @Cash.Proof.cLeaf (Obj.El q2) q7 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q56 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 (hlog M)) q55
   let q57 := Cash.Proof.pre bell 20 Cash.Proof.eps
   let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
   let q59 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
   have q60 := Cash.Proof.normSub _ _ _ _ _ q53 q56 (@Cash.Proof.aj (Obj.El q2) q7 q58 q59)
   have q61 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q60 (And.right Mtr)
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q57) rfl
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000, 0, 0⟩) (⟨0, 100000, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q54) rfl
   have q64 := Cash.Proof.mulL _ _ _ _ _ _ q62 q63 (@Cash.Proof.aj _ _ _ _)
   have q65 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q61)) q64
   have q66 := @Cash.Proof.hpos (Obj.El q2) q7 (⟨1, 0, 99999⟩) rfl
   have q67 := Eq.trans (@Cash.NSARules.nat_num _ q3) (@Cash.Proof.normNat (Obj.El q2) q7 100000)
   let q68 : (Obj.El q2) := Cash.Proof.pre (hnatCast d) 1 Cash.Proof.eps
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q7 q68) rfl
   have q70 := Cash.Proof.normMul _ _ _ _ _ q67 (@Cash.Proof.normAtom (Obj.El q2) q7 (hnatCast d)) q69
   have q71 := Cash.Proof.preR (hlog M) _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q7 q68)
   have q72 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) q71 rfl
   have q73 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (Cash.NSARules.nat_mul 100000 d) q70) (@Cash.Proof.normAtom (Obj.El q2) q7 (hlog M)) q72
   have q74 := @Cash.Proof.cLeaf (Obj.El q2) q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q75 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom _ _ _) q74
   let q76 := Cash.Proof.pre (hlog M) 1 q68
   let q77 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
   have q78 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.leaf ⟨100000, 0, 0⟩ q76) q77
   have q79 := And.right (And.right (Cash.L.HRules.hnpow M (100000 * d)))
   have q80 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q73 q75 q78) (And.right q79)
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨1, 0, 99999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q76) (@Eq.refl Bool true)
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 99999⟩) (⟨0, 1, 99999⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q8) rfl
   let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q76
   let q84 := Cash.Proof.leaf ⟨0, 1, 99999⟩ q8
   have q85 := Cash.Proof.mulL _ _ _ _ _ _ q81 q82 (@Cash.Proof.aj (Obj.El q2) q7 q83 q84)
   have q86 := Cash.L.posScaleD _ _ _ 4 q66 q85 (Cash.L.packD _ _ q80)
   have q87 := @Cash.L.unpackD (Obj.El q2) q7 (Cash.Proof.node q83 q84) Cash.Proof.Kind.eq q86
   have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q76) rfl
   have q89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 99999⟩) (⟨100000, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q8) rfl
   have q90 := @Cash.Proof.mulL (Obj.El q2) _ q83 q84 (Cash.Proof.leaf ⟨100000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨100000, 0, 0⟩ q76) q77 (Cash.Proof.node (Cash.Proof.leaf ⟨100000, 0, 0⟩ q76) q77) q88 q89 q78
   have q91 := Cash.Proof.preB bell _ _ _ 2 1 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 rfl
   have q93 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q40 q42) (@Cash.Proof.normAtom (Obj.El q2) q7 bell) q92
   have q94 := Cash.Proof.preB bell _ _ _ 3 3 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
   have q96 := Cash.Proof.preB bell _ _ _ 6 1 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q96 rfl
   have q98 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q93 q95) (@Cash.Proof.normAtom (Obj.El q2) q7 bell) q97
   have q99 := Cash.Proof.preB bell _ _ _ 7 7 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 rfl
   have q101 := Cash.Proof.preB bell _ _ _ 14 1 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q101 rfl
   have q103 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q98 q100) (@Cash.Proof.normAtom (Obj.El q2) q7 bell) q102
   have q104 := Cash.Proof.preB bell _ _ _ 15 15 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
   let q106 := Cash.Proof.pre bell 30 Cash.Proof.eps
   have q107 := @Cash.Proof.cLeaf (Obj.El q2) q7 q106 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q108 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q103 q105) q107
   let q109 := Cash.Proof.pre (hlog eps) 1 Cash.Proof.eps
   have q110 := @Cash.Proof.cLeaf (Obj.El q2) q7 q109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q111 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 (hlog eps)) q110
   let q112 := Cash.Proof.leaf ⟨0, 1, 0⟩ q106
   let q113 := Cash.Proof.leaf ⟨0, 1, 0⟩ q109
   have q114 := Cash.Proof.normSub _ _ _ _ _ q108 q111 (@Cash.Proof.aj (Obj.El q2) q7 q112 q113)
   have q115 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q114 (And.right epstr)
   have q116 := @Cash.Proof.cLeaf (Obj.El q2) q7 q106 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q117 := @Cash.Proof.cLeaf (Obj.El q2) q7 q109 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q118 := Cash.Proof.both _ _ _ _ _ _ _ q116 q117 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   have q119 := @Cash.L.unpackD (Obj.El q2) q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q106) (Cash.Proof.leaf ⟨1, 0, 0⟩ q109)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q118 (Cash.L.packD _ _ q115))
   have q120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q106) rfl
   have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q109) rfl
   have q122 := Cash.Proof.mulL _ _ _ _ _ _ q120 q121 (@Cash.Proof.aj (Obj.El q2) q7 q112 q113)
   have q123 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q87 q90) (Cash.Proof.heqMul _ _ _ q119 q122) (@Cash.Proof.right0 _ _ q112 q113 _ _ _ (@Cash.Proof.left0 _ _ _ q77 q112 _ _ (@Cash.Proof.aj _ _ _ q112)
     (@Cash.Proof.aj _ _ _ q77)) (@Cash.Proof.aj _ _ _ q113))
   have q124 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q65 q123 (@Cash.Proof.both _ _ _ _ _ q113 _ _ _ (@Cash.Proof.right0 _ _ _ q77 _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ q77)) (@Cash.Proof.ajs _ _ _ q113)
     (@Cash.Proof.aj _ _ _ _))
   let q126 := Cash.Proof.node q58 q83
   let q127 := Cash.Proof.pre bell 20 q68
   let q128 := Cash.Proof.leaf ⟨0, 1, 0⟩ q127
   let q129 := Cash.Proof.node q128 q59
   let q130 := Cash.Proof.node q126 q129
   have q131 := @Cash.Proof.both (Obj.El q2) _ q58 q128 q83 q59 q126 q129 q130 (@Cash.Proof.aj (Obj.El q2) q7 q58 q83) (@Cash.Proof.aj (Obj.El q2) q7 q128 q59) (@Cash.Proof.aj (Obj.El q2) q7 q126 q129)
   have q132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q57) rfl
   have q133 := Cash.Proof.preL bell _ _ _ 20 (@Cash.Proof.epsL (Obj.El q2) q7 q68)
   have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q133 rfl
   have q135 := @Cash.Proof.mulR (Obj.El q2) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q68) q58 q58 q128 (Cash.Proof.node q58 q128) q132 q134 (@Cash.Proof.aj (Obj.El q2) q7 q58 q128)
   have q136 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q54) rfl
   have q137 := Cash.Proof.preL (hlog M) _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q7 q68)
   have q138 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q137 rfl
   have q139 := @Cash.Proof.mulR (Obj.El q2) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q68) q59 q59 q83 (Cash.Proof.node q83 q59) q136 q138 (@Cash.Proof.ajs (Obj.El q2) q7 q59 q83)
   have q141 := fun (q125 : Cash.L.D q130 3) => Cash.L.Product.conflict _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q135 q139 q131) 4 _ _ (Cash.L.packD _ _ q61) (@Cash.L.topD _ _ _) q125 rfl
   have q142 := @Cash.L.unpackD (Obj.El q2) q7 q130 Cash.Proof.Kind.eq (Cash.L.refute _ _ q141)
   have q143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 100000, 0⟩) (⟨0, 100000, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q57) rfl
   have q144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 100000, 0⟩) (⟨0, 100000, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q76) rfl
   let q145 := Cash.Proof.leaf ⟨0, 100000, 0⟩ q76
   have q146 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.leaf ⟨0, 100000, 0⟩ q57) q145
   have q147 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 100000, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q127) (@Eq.refl Bool true)
   have q148 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 100000, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q54) rfl
   let q149 := Cash.Proof.leaf ⟨100000, 0, 0⟩ q127
   have q150 := @Cash.Proof.aj (Obj.El q2) q7 q149 (Cash.Proof.leaf ⟨100000, 0, 0⟩ q54)
   have q151 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 100000, 0⟩ q57) q145) (Cash.Proof.node q149 (Cash.Proof.leaf ⟨100000, 0, 0⟩ q54))
   have q152 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q143 q144 q146) (Cash.Proof.mulL _ _ _ _ _ _ q147 q148 q150) q151
   have q153 := @Cash.Proof.cLeaf (Obj.El q2) q7 q57 (⟨100000, 0, 0⟩) (⟨0, 100000, 0⟩) rfl
   have q154 := @Cash.Proof.cLeaf (Obj.El q2) q7 q76 (⟨100000, 0, 0⟩) (⟨0, 100000, 0⟩) rfl
   have q155 := @Cash.Proof.left0 (Obj.El q2) _ (Cash.Proof.leaf ⟨100000, 0, 0⟩ q76) q112 q145 Cash.Proof.z q112 q154 (@Cash.Proof.azl (Obj.El q2) q7 q112)
   have q156 := Cash.Proof.both _ _ _ _ _ _ _ q153 q155 (@Cash.Proof.azl (Obj.El q2) q7 q112)
   have q157 := Cash.Proof.left0 _ _ _ _ _ q156 (@Cash.Proof.aj (Obj.El q2) q7 q112 q77)
   have q158 := @Cash.Proof.cLeaf (Obj.El q2) q7 q54 (⟨0, 100000, 0⟩) (⟨100000, 0, 0⟩) rfl
   have q159 := @Cash.Proof.left1 (Obj.El q2) _ q113 (Cash.Proof.leaf ⟨0, 100000, 0⟩ q54) (Cash.Proof.leaf ⟨100000, 0, 0⟩ q54) Cash.Proof.z q113 q158 (@Cash.Proof.azr (Obj.El q2) q7 q113)
   have q160 := Cash.Proof.right1 _ _ _ _ _ q159 (@Cash.Proof.aj (Obj.El q2) q7 q149 q113)
   have q161 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q112 q77) (Cash.Proof.node q149 q113)
   have q162 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q124 (Cash.Proof.heqMul _ _ _ q142 q152) (Cash.Proof.both _ _ _ _ _ _ _ q157 q160 q161)
   have q163 := @Cash.Proof.cLeaf (Obj.El q2) q7 q127 (⟨100000, 0, 0⟩) (⟨0, 100000, 0⟩) rfl
   have q164 := Cash.Proof.preR bell _ _ _ 20 (@Cash.Proof.epsR (Obj.El q2) q7 q68)
   have q165 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100000, 0, 0⟩) q164 rfl
   have q166 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Obj.El q2) q7 100000) (@Cash.Proof.normAtom (Obj.El q2) q7 (hnatCast d)) q69
   have q167 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q166 q53 q165) q163
   have q168 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q103 q105) q167 (@Cash.Proof.aj _ _ _ _)
   have q169 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q168 this
   have q170 := @Cash.Proof.cLeaf (Obj.El q2) q7 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q171 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 (hlog eps⁻¹)) q170
   have q172 := Cash.Proof.normSub _ _ _ _ _ q111 q171 (@Cash.Proof.ajs (Obj.El q2) q7 q113 q10)
   have q173 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q172 (And.right (And.right (Cash.L.HRules.inv eps)))
   have q174 := @Cash.Proof.cLeaf (Obj.El q2) q7 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q175 := Cash.Proof.both _ _ _ _ _ _ _ q174 q117 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   let q176 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
   have q177 := @Cash.L.unpackD (Obj.El q2) q7 (Cash.Proof.node q176 (Cash.Proof.leaf ⟨1, 0, 0⟩ q109)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q175 (Cash.L.packD _ _ q173))
   have q178 := Cash.Proof.hadd _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q169)) q177 (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.right0 _ _ q176 _ _ _ _ (@Cash.Proof.aj _ _ _ q176) (@Cash.Proof.aj _ _ _ _))
     (@Cash.Proof.aj _ _ _ _))
   have q179 := @Cash.Proof.left0 (Obj.El q2) _ q112 q77 (Cash.Proof.leaf ⟨1, 0, 0⟩ q106) Cash.Proof.z q77 q116 (@Cash.Proof.azl (Obj.El q2) q7 q77)
   have q180 := @Cash.Proof.right0 (Obj.El q2) _ (Cash.Proof.leaf ⟨0, 100000, 0⟩ q127) q176 q149 Cash.Proof.z q176 q163 (@Cash.Proof.azl (Obj.El q2) q7 q176)
   have q181 := Cash.Proof.both _ _ _ _ _ _ _ q180 q117 (@Cash.Proof.azr (Obj.El q2) q7 q176)
   have q182 := Cash.Proof.both _ _ _ _ _ _ _ q179 q181 (@Cash.Proof.aj (Obj.El q2) q7 q77 q176)
   have q183 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q162 q178 q182
   have q185 := fun (q1 : ¬q4 ≤ eps⁻¹) => have q36 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q35 (Cash.Proof.negLE _ _ _ q1) :); have q38 := (fun (q5 : Cash.L.D q11 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
     (@Cash.L.linkGiven _ _ _ q4 _ _ (@Cash.Proof.normAtom _ _ q4) (@Cash.Proof.normAtom _ _ _)) (@Cash.L.linkGiven _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normAtom _ _ _)) (@Cash.Proof.left1 _ _ _ _ _ _ _
     (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _)) (@Cash.Proof.left1 _ _ _ q10 _ _ _ (@Cash.Proof.cLeaf _ _ q9 _ _ rfl) (@Cash.Proof.azr _ _ _)) _ _ 1 _ (@Cash.L.topD _ _ _) (Cash.L.refute _ _ q31)
     (Cash.L.packD _ _ q36) q5 rfl :); have q39 := (@Cash.L.unpackD (Obj.El q2) q7 q11 Cash.Proof.Kind.gt (Cash.L.refute _ _ q38) :); have q184 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q39 q183
     (@Cash.Proof.both _ _ _ q10 q77 q176 _ _ _ q74 q174 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q184 :)
   exact Classical.byContradiction q185)

theorem eps_N : hlog eps⁻¹ ^ 10000 ≤ N := by
  have : hlog eps⁻¹ = bell^30 := by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := hlog eps⁻¹
                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q4 : (Cash.Proof.Setup (Obj.El (fixed ℝ))) := { f := instFieldHy, o := instLinearOrderHy, h := q3 }
                                     have q5 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Obj.El (fixed ℝ)) q4 bell)
                                     have q6 := @Cash.Proof.epsL (Obj.El (fixed ℝ)) q4 Cash.Proof.eps
                                     have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB bell _ _ _ 1 1 q6) rfl
                                     have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB bell _ _ _ 2 1 q6) rfl
                                     have q9 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q5 q7) (@Cash.Proof.normAtom (Obj.El (fixed ℝ)) q4 bell) q8
                                     have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB bell _ _ _ 3 3 q6) rfl
                                     have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB bell _ _ _ 6 1 q6) rfl
                                     have q12 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q9 q10) (@Cash.Proof.normAtom (Obj.El (fixed ℝ)) q4 bell) q11
                                     have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB bell _ _ _ 7 7 q6) rfl
                                     have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB bell _ _ _ 14 1 q6) rfl
                                     have q15 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q12 q13) (@Cash.Proof.normAtom (Obj.El (fixed ℝ)) q4 bell) q14
                                     have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB bell _ _ _ 15 15 q6) rfl
                                     have q17 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q4 (Cash.Proof.pre bell 30 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q18 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ q15 q16) q17
                                     have q19 := @Cash.Proof.normAtom (Obj.El (fixed ℝ)) q4 (hlog eps)
                                     have q20 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q4 (Cash.Proof.pre (hlog eps) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q21 := @Cash.Proof.aj (Obj.El (fixed ℝ)) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre bell 30 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog eps) 1 Cash.Proof.eps))
                                     have q22 := Cash.Proof.normSub _ _ _ _ _ q18 (Cash.Proof.normNeg _ _ _ q19 q20) q21
                                     have q23 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q22 (And.right epstr)
                                     have q24 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q4 (Cash.Proof.pre bell 30 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q25 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q4 (Cash.Proof.pre (hlog eps) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q26 := @Cash.Proof.azl (Obj.El (fixed ℝ)) q4 Cash.Proof.z
                                     have q27 := Cash.L.negD _ _ 4 (Cash.Proof.both _ _ _ _ _ _ _ q24 q25 q26) (Cash.L.packD _ _ q23)
                                     have q28 := @Cash.L.unpackD (Obj.El (fixed ℝ)) q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre bell 30 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                       (hlog eps) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq q27
                                     have q29 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El (fixed ℝ)) q4 q2) q29
                                     have q31 := @Cash.Proof.ajs (Obj.El (fixed ℝ)) q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog eps) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                     have q32 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q19 q20) q30 q31
                                     have q33 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q32 (And.right (And.right (Cash.L.HRules.inv eps)))
                                     have q34 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q35 := Cash.L.negD _ _ 4 (Cash.Proof.both _ _ _ _ _ _ _ q34 q25 q26) (Cash.L.packD _ _ q33)
                                     have q36 := @Cash.L.unpackD (Obj.El (fixed ℝ)) q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                       (hlog eps) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq q35
                                     have q37 := @Cash.Proof.epsR (Obj.El (fixed ℝ)) q4 (Cash.Proof.pre q2 1 Cash.Proof.eps)
                                     have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q37 rfl
                                     have q39 := @Cash.Proof.epsR (Obj.El (fixed ℝ)) q4 (Cash.Proof.pre (hlog eps) 1 Cash.Proof.eps)
                                     have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q39 rfl
                                     have q41 := Cash.Proof.mulL _ _ _ _ _ _ q38 q40 (@Cash.Proof.aj _ _ _ _)
                                     have q42 := Cash.Proof.hadd _ _ _ _ _ q28 (Cash.Proof.heqMul _ _ _ q36 q41) (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.right1 _ _ _ _ _ _ _ q20 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _))
                                     have q46 := fun (q44 : (Cash.Proof.cmp Cash.Proof.Kind.gt q2 (bell ^ 30) :)) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ _ q2 _ _ _ (Cash.Proof.powDouble _ _ _ _ q15 q16) q30
                                       (@Cash.Proof.aj _ _ _ _)) q44
                                     have q49 := fun (q47 : (Cash.Proof.cmp Cash.Proof.Kind.gt (bell ^ 30) q2 :)) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub _ _ q2 _ _ _ _ (@Cash.Proof.normAtom (Obj.El (fixed ℝ)) q4 q2) q18
                                       (@Cash.Proof.ajs _ _ _ _)) q47
                                     have q53 := fun (q1 : (¬q2 = bell ^ 30 :)) => have q51 := (fun (q43 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre bell 30 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                       (Cash.Proof.pre q2 1 Cash.Proof.eps))) 4) => Cash.L.orClash _ _ _ _ (Or.imp q46 q49 (Cash.Proof.neCases _ _ _ q1)) (@Cash.L.weaken _ _ _ 4 6 rfl q43) (@Cash.L.negD _ _ _ _ 5
                                       (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q17 q34 q26) (@Cash.L.weaken _ _ _ 4 5 rfl q43)) :); have q52 := (Cash.L.intersect _ 4 _ (Cash.L.packD _ Cash.Proof.Kind.eq q42) (Cash.L.refute _ _ q51) :);
                                       (Cash.L.botD _ q52 :)
                                     exact Classical.byContradiction q53)
  rw [this]; (set_option backward.isDefEq.respectTransparency false in
              let q2 := (bell ^ 30) ^ 10000
              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
              let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
              have q7 := fun (q3 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
              have q8 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 20 rfl)
              have q9 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 20) (Tropic.Step.one q5)) (@Iff.refl _) q8
              let q10 := Ej 75
              let q11 := Tropic.Op.sub q5 (Ej 0) q10
              let q12 := Q 510000000
              let q13 : (Tropic.Basis q5) := { base := 1220009, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => q10) fun h => Ej 20)) (Tropic.fork q5 4 (Tropic.fork q5 3
                                                 (fun h => bell ^ 30) fun h => q2) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Ej 20)) fun h => q11))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (Ej 0) q12)
                (Tropic.fork q5 8 (fun h => q12) fun h => Ej 0)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Tropic.Op.sub q5 (Ej 0) (Ej 20)) fun h => Tropic.Op.sub q5 q2 (hnatCast N)) (Tropic.fork q5 12 (fun h => hnatCast N) fun h =>
                Tropic.Op.sub q5 (hnatCast N) q10))) }
              have q14 := Tropic.spot_intro q5 q13 2 (Ej 20) 1220009 rfl rfl
              have q15 := Tropic.spot_intro q5 q13 3 (bell ^ 30 :) 1220009 rfl rfl
              have q16 := Tropic.Mag.ofPow _ _ _ _ q14 _ _ q15 _ (@Eq.refl (Hy ℝ) (bell ^ 30 :)) (Tropic.Step.cmp_z _ _ _ _ q9)
              have q17 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Ej 20) _ q16) 10000
              have q20 := fun (q18 : (Tropic.Good q5 false false (bell ^ 30) :)) => Tropic.Step.cmp_z _ _ _ _ q9 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ _ 29 (@Eq.refl (Hy ℝ) (bell ^ 30 :))) q18)
              have q21 := Tropic.Mag.ofPow _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q13 4 q2 1220009 rfl rfl) _ rfl q20
              have q22 := Tropic.Mag.ofUnit _ _ (Ej 20) _ q21
              have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 _ 1220009 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q17 _ q22)
              have q24 := Tropic.spot_intro q5 q13 5 (Tropic.Step.cost q5 (Ej 20)) 1220009 rfl rfl
              have q25 := Tropic.Mag.marked _ _ _ _ _ q24 (Tropic.Mag.rootMark q5 (Ej 20))
              have q26 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q25 300000) _ (@Tropic.Mag.times q5 q13 _ _ (@Tropic.Mag.weak q5 q13 _ _ _ _ q14 _ _ q24 (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q9)
                (@Tropic.Mag.twoMark q5 _)) 300000)
              let q28 := Tropic.Step.two q5
              have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 7 _ 1220009 rfl rfl) q12 _ (@Tropic.spot_intro q5 q13 8 q12 1220009 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 9 _ 1220009 rfl rfl)
                (@Tropic.Op.subRow q5 _ q12)) _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q11 _ (Tropic.spot_intro q5 q13 6 q11 1220009 rfl rfl) q10 _ (Tropic.spot_intro q5 q13 1 q10 1220009 rfl rfl) _ _
                (@Tropic.spot_intro q5 q13 9 _ 1220009 rfl rfl) (@Tropic.Op.subRow q5 _ q10)))
              have q31 := Tropic.spot_intro q5 q13 0 (Tropic.Step.one q5) 1220009 rfl rfl
              have q32 := Tropic.Mag.ofUnit _ _ (Ej 20) _ (Tropic.Mag.ofOne _ _ _ q31)
              have q33 := Tropic.Mag.weak _ _ _ q28 _ _ q14 _ _ q24 (Tropic.Step.cost_lb q5 (Ej 20)) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q5 (Ej 20))
              have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 10 _ 1220009 rfl rfl) _ _ q14 _ _ (@Tropic.spot_intro q5 q13 9 _ 1220009 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _
                (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 7 _ 1220009 rfl rfl) q12 _ (Tropic.spot_intro q5 q13 8 q12 1220009 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 9 _ 1220009 rfl rfl)
                (@Tropic.Op.subRow q5 _ q12)))
              have q37 := Tropic.spot_intro q5 q13 10 (Tropic.Op.sub q5 (Ej 0) (Ej 20)) 1220009 rfl rfl
              have q38 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 0) (Ej 20))) (Tropic.Op.leSub q5 (Ej 0) (Ej 20)) (@And.left _ _ (@Ej_trigger _))
              have q39 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Ej 0) q12)) (Tropic.Op.eqSub q5 (Ej 0) q12) (And.left (And.right (Ej_trigger 75)))
              have q40 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q5 q13 7 _ 1220009 rfl rfl) (Tropic.Step.of_zero _ _ false q39)
              have q41 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1220009 10))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q37 q38) (Tropic.Pack.spot (Nat.pow 1220009 7)) q40
              have q43 := fun (q34 : ¬Tropic.Promo q5 true q12 (Ej 20)) => have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q35) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1220009 2)))
                (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q34) :); (Tropic.Lin.finish q5 q13 true q12 true (Tropic.Pack.spot (Nat.pow 1220009 8)) (Tropic.spot_intro q5 q13 8 q12 1220009 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1220009 10)) (Tropic.Pack.spot (Nat.pow 1220009 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 1220009 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1220009 7)) (Tropic.Pack.spot (Nat.pow 1220009 8))) (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 1220009 9)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1220009 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 1220009 10))) (Tropic.Pack.spot (Nat.pow 1220009 7)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q41) 0 (@Tropic.checked q5 q13 _ 1220009 rfl rfl) (@Iff.mp _ _
                (@Tropic.Op.ltNot q5 _ q12) (@And.left _ _ (@Q_large _))) :)
              have q44 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q43)
              have q47 := fun (q45 : Tropic.Good q5 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q12) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q12 true q45)
              have q48 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q5 q13 8 q12 1220009 rfl rfl) _ _ q14 q44 q47 (Tropic.Mag.twoMark q5 (Ej 20))
              have q49 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 20) 75 rfl)
              have q50 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 20) q10 (Tropic.Step.one q5)) (@Iff.refl _) q49
              have q54 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1220009 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1220009 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                (Nat.pow 1220009 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1220009 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1220009 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1220009 2))))
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1220009 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1220009 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1220009 8)) (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 1220009 1)))))))) 1220009 rfl rfl
              have q56 := fun (q30 : Tropic.Cmp q5 q28 q10 q12) => have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q10 1220009 rfl rfl) _ _ (Tropic.spot_intro q5 q13 8 q12 1220009 rfl rfl) q30
                (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q5 (Ej 20)) :); have q52 := (Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q48 _ q51) :); have q53 := (Tropic.Mag.plus _ _ _ _
                (Tropic.Mag.plus _ _ _ _ q32 _ q25) _ q52 :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ (Tropic.spot_intro q5 q13 1 q10 1220009 rfl rfl) q50 q7 _ q53 q54 :); (Tropic.Mag.finish _ _ q55 :)
              have q57 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q13 8 q12 1220009 rfl rfl) q56
              have q58 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q10 _ q29) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1220009 8))) q57
              have q60 := Tropic.Lin.ofGood _ _ false q10 true _ _ (@Tropic.spot_intro q5 q13 7 _ 1220009 rfl rfl) q39
              have q63 := fun (q27 : ¬Tropic.Cmp q5 q28 q10 q11) => have q59 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q13 6 q11 1220009 rfl rfl) q27 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 1220009 7))) q60 (Tropic.Pack.spot (Nat.pow 1220009 6)) q59 :);
                (Tropic.Lin.finish q5 q13 false q10 true (Tropic.Pack.spot (Nat.pow 1220009 1)) (Tropic.spot_intro q5 q13 1 q10 1220009 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.spot (Nat.pow 1220009 7)) (Tropic.Pack.spot (Nat.pow 1220009 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1220009 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 1220009 6)) (Tropic.Pack.spot (Nat.pow 1220009 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1220009 9)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1220009 8)))) (Tropic.Pack.plus (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 1220009 7))) (Tropic.Pack.spot (Nat.pow 1220009 6)))) (Tropic.Lin.plus _ _ _ _ _ q58 _ q61) 0 (@Tropic.checked q5 q13 _ 1220009 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q50) :)
              have q64 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q10 1220009 rfl rfl) _ _ (Tropic.spot_intro q5 q13 6 q11 1220009 rfl rfl) (Classical.byContradiction q63) (Tropic.Step.cmp_z _ _ _ _ q50)
                (Tropic.Mag.twoMark q5 (Ej 20))
              have q66 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 11 _ 1220009 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 12 _ 1220009 rfl rfl) q2 _
                (Tropic.spot_intro q5 q13 4 q2 1220009 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 7 _ 1220009 rfl rfl) q12 _
                (Tropic.spot_intro q5 q13 8 q12 1220009 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 9 _ 1220009 rfl rfl) (@Tropic.Op.subRow q5 _ q12)))
              have q67 := Tropic.spot_intro q5 q13 9 (Ej 0) 1220009 rfl rfl
              have q68 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 6 q11 1220009 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q10 1220009 rfl rfl) _ _ q67 (Tropic.Op.subRow q5 (Ej 0) q10)
              have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 13 _ 1220009 rfl rfl) q10 _ (Tropic.spot_intro q5 q13 1 q10 1220009 rfl rfl) _ _
                (@Tropic.spot_intro q5 q13 12 _ 1220009 rfl rfl) (@Tropic.Op.subRow q5 _ q10))) _ q68
              have q70 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q66 _ q69)
              have q79 := fun (q77 : ¬Tropic.Good q5 true false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q12) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q77)
              have q80 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q5 q13 8 q12 1220009 rfl rfl) (Classical.byContradiction q79)
              have q81 := Tropic.spot_intro q5 q13 13 (Tropic.Op.sub q5 (hnatCast N) q10) 1220009 rfl rfl
              have q82 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q10) (@EjN_cast _))
              have q83 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 1220009 7)) (@Tropic.Lin.ofGood q5 q13 _ q11 _ _ _ (@Tropic.spot_intro q5 q13 7 _ 1220009 rfl rfl) (Tropic.Step.of_zero _ _ false q39)) (Tropic.Pack.spot
                (Nat.pow 1220009 13)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q81 q82)
              have q84 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 1220009 8)) q80 _ q83
              have q89 := fun (q86 : Tropic.Good q5 true false q11) => have q87 := (Tropic.Step.sign_zero _ _ q86 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ q10) (@And.left _ _ (Ej_trigger 75))) :);
                (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q63) (Tropic.Step.cmp_z _ _ _ _ q50) q87 :)
              have q92 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q63) (Tropic.Step.cmp_z _ _ _ _ q50)
              have q95 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1220009 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1220009 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                (Nat.pow 1220009 0)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1220009 2)) 30) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1220009 3)))) 10000) (Tropic.Pack.plus
                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1220009 3)) 10000) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1220009 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 1220009 5))) 300000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1220009 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1220009 2)))) 300000)) (Tropic.Pack.plus (Tropic.Pack.plus
                (Tropic.Pack.spot (Nat.pow 1220009 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1220009 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1220009 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 1220009 6)))))))) 1220009 rfl rfl
              have q97 := fun (q1 : ¬q2 ≤ hnatCast N) => have q74 := (fun (q72 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q2 (hnatCast N))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q2 _) (@Tropic.Step.sign_cover q5 _ q72)) :);
                have q75 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q5 q13 11 _ 1220009 rfl rfl) (Classical.byContradiction q74) :); have q91 := (fun (q65 : ¬Tropic.Cmp q5 q28 q11 q2) =>
                have q71 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q13 4 q2 1220009 rfl rfl) q65 :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1220009 4))) q71 (Tropic.Pack.spot
                (Nat.pow 1220009 11)) q75 :); have q85 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q70 _ q76) _ q84 :); (Tropic.Lin.finish q5 q13 true q11 false (Tropic.Pack.spot (Nat.pow 1220009 6))
                (Tropic.spot_intro q5 q13 6 q11 1220009 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1220009 11))
                (Tropic.Pack.spot (Nat.pow 1220009 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1220009 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1220009 7)) (Tropic.Pack.spot
                (Nat.pow 1220009 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1220009 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1220009 13)) (Tropic.Pack.spot
                (Nat.pow 1220009 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1220009 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1220009 6)) (Tropic.Pack.spot (Nat.pow 1220009 1))) (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 1220009 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1220009 4))) (Tropic.Pack.spot (Nat.pow 1220009 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1220009 8))
                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1220009 7)) (Tropic.Pack.spot (Nat.pow 1220009 13))))) q85 0 (@Tropic.checked q5 q13 _ 1220009 rfl rfl) q89 :) :); have q93 := (Tropic.Mag.weak _ _ _ _ _ _
                (Tropic.spot_intro q5 q13 6 q11 1220009 rfl rfl) _ _ (Tropic.spot_intro q5 q13 4 q2 1220009 rfl rfl) (Classical.byContradiction q91) q92 (Tropic.Mag.twoMark q5 (Ej 20)) :); have q94 := (Tropic.Mag.plus _ _ _ _ q26 _
                (Tropic.Mag.plus _ _ _ _ q64 _ q93) :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ (Tropic.spot_intro q5 q13 1 q10 1220009 rfl rfl) q50 q7 _ (Tropic.Mag.plus _ _ _ _ q23 _ q94) q95 :); (Tropic.Mag.finish _ _ q96 :)
              exact Classical.byContradiction q97)

structure On (x : Hy Gate.Dial) : Prop where
  env : (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Housing.Env) (fun ρ => (delta% ρ.2).toEnv) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed Housing.Env) (by
            (set_option backward.isDefEq.respectTransparency false in
             have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q2
               (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Housing.Env) (fun ρ => ρ.2.toEnv) _ (fixed Housing.Env) _ q4 (@Transfer.tr_std q1 Type Housing.Env) :); (Transfer.doneBase q1 _ q5 :) :);
               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q6 :)
             exact Transfer.doneClose _ _ q8))) = env
  drum : Drum.On (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Inv.Scale) (fun ρ => (delta% ρ.2).I) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed Inv.Scale) (by
                     (set_option backward.isDefEq.respectTransparency false in
                      have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q2
                        (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Inv.Scale) (fun ρ => ρ.2.I) _ (fixed Inv.Scale) _ q4 (@Transfer.tr_std q1 Type Inv.Scale) :); (Transfer.doneBase q1 _ q5 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q6 :)
                      exact Transfer.doneClose _ _ q8)))
  N : (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).N) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℕ) (by
          (set_option backward.isDefEq.respectTransparency false in
           have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q2
             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.N) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q6 :)
           exact Transfer.doneClose _ _ q8))) = N
  n : (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).n) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℕ) (by
          (set_option backward.isDefEq.respectTransparency false in
           have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q2
             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.n) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q6 :)
           exact Transfer.doneClose _ _ q8))) = n
  k : (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).k) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℕ) (by
          (set_option backward.isDefEq.respectTransparency false in
           have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q2
             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.k) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q6 :)
           exact Transfer.doneClose _ _ q8))) = k

theorem On.width {x} (h : On x) : (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℝ) (fun ρ => Gate.Dial.width (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℝ)
  (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial)
                                         (fixed Gate.Dial) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Gate.Dial.width ρ.2) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :);
                                         (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q6 :)
                                       exact Transfer.doneClose _ _ q8))) = W := by
  unfold W
  rw [←h.n,←h.k]
  (suffices q0 : ∀ {x : Gate.Dial}, Gate.Dial.width x = Nat.cast x.k * Real.log (Nat.cast (nat_lit 2)) / Nat.cast x.n from (by
      set_option backward.isDefEq.respectTransparency false in
      have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Gate.Dial) (q6 : Rep q4 x q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q5
        (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Gate.Dial.width ρ.2) _ (fixed ℝ) _ q7 (@Transfer.tr_std q4 Type ℝ) :); (Transfer.doneBase q4 _ q8 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Gate.Dial) q9 :)
      let q14 := Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x
      have q22 := fun (q15 : ShelfModel.Stage) => have q20 := (fun (q16 : ShelfModel.Sample → Gate.Dial) (q17 : Rep q15 x q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q16
        (@Transfer.Prog.models_empty q15) q17 :); have q19 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.k) _ (fixed ℕ) _ q18 (@Transfer.tr_std q15 Type ℕ) :); (Transfer.doneBase q15 _ q19 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type Gate.Dial) q20 :)
      have q23 := Transfer.doneClose _ _ q22
      let q24 := Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => ρ.2.k) q14 (fixed ℕ) q23
      let q25 : (Hy ℝ) := hnatCast q24
      have q26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q27 := q25 * hlog 2
      have q35 := fun (q28 : ShelfModel.Stage) => have q33 := (fun (q29 : ShelfModel.Sample → Gate.Dial) (q30 : Rep q28 x q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q29
        (@Transfer.Prog.models_empty q28) q30 :); have q32 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.n) _ (fixed ℕ) _ q31 (@Transfer.tr_std q28 Type ℕ) :); (Transfer.doneBase q28 _ q32 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type Gate.Dial) q33 :)
      have q36 := Transfer.doneClose _ _ q35
      let q37 := Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => ρ.2.n) q14 (fixed ℕ) q36
      let q38 : (Hy ℝ) := hnatCast q37
      have q39 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q27 q38
      have q56 := fun (q1 : ShelfModel.Stage) => have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :);
        have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q43 :); have q54 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial)
        (fixed Gate.Dial) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q24 _
        (fun i => (q2 i).k) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q12) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q24) _ q40 :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q25 _ (fun i => Nat.cast (q2 i).k) (@Transfer.Prog.models_empty q1) q41 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog 2) _ (fun i =>
        Real.log (Nat.cast 2)) q42 q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q25 (hlog 2)) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q27 _ (fun i => Nat.cast
        (q2 i).k * Real.log (Nat.cast 2)) (@Transfer.Prog.models_empty q1) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q37 _ (fun i => (q2 i).n) (@Transfer.Prog.models_empty q1)
        (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q12) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q37) _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q38 _ (fun i =>
        Nat.cast (q2 i).n) q47 q49 :); have q51 := (Transfer.tr_eq _ _ _ _ _ _ q13 (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q50) :); have q53 := (Transfer.finish _ _ q51 (fun (q52 : ShelfModel.Sample) => @q0 (q2 q52)) :);
        (Transfer.doneBase q1 _ q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q54 :)
      exact Transfer.doneClose _ _ q56); clear x h; intro x); rfl

set_option maxHeartbeats 4000000 in
theorem start : ∃ x, On x := by
  obtain ⟨i,hi⟩ := Drum.start
  suffices ∃ x : Hy Gate.Dial, (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Housing.Env) (fun ρ => (delta% ρ.2).toEnv) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x)
    (fixed Housing.Env) (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q2
                                      (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Housing.Env) (fun ρ => ρ.2.toEnv) _ (fixed Housing.Env) _ q4 (@Transfer.tr_std q1 Type Housing.Env) :);
                                      (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q6 :)
                                    exact Transfer.doneClose _ _ q8))) = env ∧ (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Inv.Scale) (fun ρ => (delta% ρ.2).I) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed Inv.Scale) (by
                                                                                   (set_option backward.isDefEq.respectTransparency false in
                                                                                    have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _
                                                                                      (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Inv.Scale) (fun ρ =>
                                                                                      ρ.2.I) _ (fixed Inv.Scale) _ q4 (@Transfer.tr_std q1 Type Inv.Scale) :); (Transfer.doneBase q1 _ q5 :) :);
                                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q6 :)
                                                                                    exact Transfer.doneClose _ _ q8))) = i ∧
      (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).N) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℕ) (by
          (set_option backward.isDefEq.respectTransparency false in
           have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ x _ q2
             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.N) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q6 :)
           exact Transfer.doneClose _ _ q8))) = N ∧ (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).n) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℕ) (by
                                                        (set_option backward.isDefEq.respectTransparency false in
                                                         have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial)
                                                           (fixed Gate.Dial) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.n) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :);
                                                           (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q6 :)
                                                         exact Transfer.doneClose _ _ q8))) = n ∧ 
                                (Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).k) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℕ) (by
                                    (set_option backward.isDefEq.respectTransparency false in
                                     have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Gate.Dial) (q3 : Rep q1 x q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial)
                                       (fixed Gate.Dial) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.k) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :);
                                       (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Gate.Dial) q6 :)
                                     exact Transfer.doneClose _ _ q8))) = k by
    obtain ⟨x,a,b,c,d',e⟩ := this
    exact ⟨x,a,b.symm ▸ hi,c,d',e⟩
  have G := hi.2.2.1
  have a0 : 1000000 ≤ (d : ℝˢ) := by rw [dtr]; (set_option backward.isDefEq.respectTransparency false in
                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                let q6 := Tropic.Step.one q5
                                                have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                let q9 := Tropic.Step.two q5
                                                let q10 := Q 510000000
                                                let q11 : (Hy ℝ) := hnatCast N0 ^ 200
                                                let q12 : (Hy ℝ) := hnatCast Geo.n
                                                let q13 := q12 ^ 128
                                                let q14 : (Tropic.Basis q5) := { base := 53252197, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q10) fun h => hnatCast N0))
                                                                                   (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => q12) fun h => q13))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q12 ^ 1048576)
                                                  (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 (hnatCast N0) q13) fun h => Tropic.Op.sub q5 (q12 ^ 1048576) q10)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => 1000000) fun h =>
                                                  Tropic.Op.sub q5 1000000 (hnatCast Geo.ballast)) (Tropic.fork q5 11 (fun h => hnatCast Geo.ballast) fun h => Tropic.Op.sub q5 (hnatCast Geo.ballast) q11))) }
                                                have q15 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q14 0 q6 53252197 rfl rfl)
                                                have q16 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q15)
                                                have q17 := Tropic.spot_intro q5 q14 2 (hnatCast N0) 53252197 rfl rfl
                                                have q19 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 7 _ 53252197 rfl rfl) q13 _
                                                  (Tropic.spot_intro q5 q14 5 q13 53252197 rfl rfl) _ _ q17 (@Tropic.Op.subRow q5 _ q13)))
                                                have q20 := Tropic.spot_intro q5 q14 7 (Tropic.Op.sub q5 (hnatCast N0) q13) 53252197 rfl rfl
                                                have q21 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q13) Geo.N0_trigger)
                                                let q24 := Tropic.Step.zero q5
                                                have q27 := fun (q23 : Tropic.Good q5 true true q13) => have q25 := (Tropic.Step.of_zero q5 q12 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q12 q13 127 rfl) (@Tropic.Step.sign_zero q5 q13
                                                  (@Tropic.Step.pow_even q5 q12 q13 64 rfl) q23)) :); (@Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 q24 q12) (@And.left _ _ Geo.n_trigger) q25 :)
                                                have q29 := fun (q18 : ¬Tropic.Cmp q5 q9 q13 (hnatCast N0)) => have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53252197 2)))
                                                  (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q18) (Tropic.Pack.spot (Nat.pow 53252197 7)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q20 q21) :);
                                                  (Tropic.Lin.finish q5 q14 true q13 true (Tropic.Pack.spot (Nat.pow 53252197 5)) (Tropic.spot_intro q5 q14 5 q13 53252197 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53252197 7)) (Tropic.Pack.spot (Nat.pow 53252197 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53252197 2))))) (Tropic.Pack.plus
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53252197 2))) (Tropic.Pack.spot (Nat.pow 53252197 7)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q22) 0
                                                     (@Tropic.checked q5 q14 _ 53252197 rfl rfl) q27 :)
                                                have q33 := fun (q30 : Tropic.Good q5 false false q13) => have q31 := (Tropic.Step.of_zero q5 q12 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q12 q13 127 rfl) q30) :);
                                                  (@Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 q24 q12) (@And.left _ _ Geo.n_trigger) q31 :)
                                                have q34 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q33
                                                have q35 := Tropic.Mag.ofPow _ _ _ _ q17 _ _ (Tropic.spot_intro q5 q14 3 q11 53252197 rfl rfl) _ rfl q34
                                                have q36 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q35)
                                                have q37 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q16 999) _ (Tropic.Mag.times _ _ _ _ q36 1024)
                                                have q40 := fun (q38 : Tropic.Good q5 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 q24 q12) (@And.left _ _ Geo.n_trigger)
                                                  (Tropic.Step.of_zero q5 q12 true q38)
                                                have q41 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q14 4 q12 53252197 rfl rfl) _ _ (Tropic.spot_intro q5 q14 5 q13 53252197 rfl rfl) _ rfl q40
                                                have q42 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q41)
                                                have q43 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q5 q14 q9 _ (@Tropic.Mag.ofPow q5 q14 q12 _ (Tropic.spot_intro q5 q14 4 q12 53252197 rfl rfl) _ _
                                                  (@Tropic.spot_intro q5 q14 6 _ 53252197 rfl rfl) 1048576 rfl q40)) 25
                                                have q44 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q42 204800) _ q43
                                                have q45 := Tropic.Mag.strong _ _ q9 _ _ _ (Tropic.spot_intro q5 q14 0 q6 53252197 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q10 53252197 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                  (@Q_large _))) q8
                                                have q46 := Tropic.spot_intro q5 q14 6 (q12 ^ 1048576 :) 53252197 rfl rfl
                                                have q48 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 8 _ 53252197 rfl rfl) q10 _
                                                  (Tropic.spot_intro q5 q14 1 q10 53252197 rfl rfl) _ _ q46 (@Tropic.Op.subRow q5 _ q10)))
                                                have q49 := Tropic.spot_intro q5 q14 8 (Tropic.Op.sub q5 (q12 ^ 1048576) q10 :) 53252197 rfl rfl
                                                have q50 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q10) (@And.right _ _ Geo.n_trigger))
                                                have q53 := fun (q47 : (¬Tropic.Cmp q5 q9 q10 (q12 ^ 1048576) :)) => have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53252197 6)))
                                                  (Tropic.Lin.ofSmall _ _ true _ true _ _ q46 q47) (Tropic.Pack.spot (Nat.pow 53252197 8)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q49 q50) :);
                                                  (Tropic.Lin.finish q5 q14 true q10 true (Tropic.Pack.spot (Nat.pow 53252197 1)) (Tropic.spot_intro q5 q14 1 q10 53252197 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53252197 8)) (Tropic.Pack.spot (Nat.pow 53252197 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53252197 6))))) (Tropic.Pack.plus
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53252197 6))) (Tropic.Pack.spot (Nat.pow 53252197 8)))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q51) 0 (@Tropic.checked q5 q14 _ 53252197 rfl rfl)
                                                     (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q24 q10) (@And.left _ _ (@Q_large _))) :)
                                                have q56 := fun (q54 : Tropic.Good q5 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q5 true true q10) (Tropic.Op.ltNot q5 q24 q10) (@And.left _ _ (@Q_large _))
                                                  (Tropic.Step.of_zero q5 q10 true q54)
                                                have q57 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q10 53252197 rfl rfl) _ _ q46 (Classical.byContradiction q53) q56 (Tropic.Mag.rootMark q5 q9)
                                                have q58 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q45 24) _ (Tropic.Mag.times _ _ _ _ q57 25)
                                                have q60 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 10 _ 53252197 rfl rfl) _ _
                                                  (@Tropic.spot_intro q5 q14 11 _ 53252197 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 9 _ 53252197 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _
                                                  (@Tropic.spot_intro q5 q14 12 _ 53252197 rfl rfl) q11 _ (Tropic.spot_intro q5 q14 3 q11 53252197 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 11 _ 53252197 rfl rfl) (@Tropic.Op.subRow q5 _ q11)))
                                                have q61 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.rscale q5 q14 _ _ (@Tropic.spot_intro q5 q14 9 _ 53252197 rfl rfl) q6 _
                                                  (Tropic.spot_intro q5 q14 0 q6 53252197 rfl rfl) 1 1000000 (@Tropic.Op.castRow q5 1000000))) _ q60
                                                have q69 := Tropic.spot_intro q5 q14 12 (Tropic.Op.sub q5 (hnatCast Geo.ballast) q11) 53252197 rfl rfl
                                                have q70 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q11) Geo.ballast_trigger)
                                                have q74 := fun (q72 : Tropic.Good q5 true true q11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q33 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q11 199 rfl)
                                                  (@Tropic.Step.sign_zero q5 q11 (@Tropic.Step.pow_even q5 _ q11 100 rfl) q72))
                                                have q79 := fun (q77 : Tropic.Good q5 false false q11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q33 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q11 199 rfl) q77)
                                                have q83 := @Iff.mp _ (¬Tropic.Cmp q5 q9 q10 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                have q84 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53252197 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53252197 0)))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53252197 0))) 999) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53252197 2)) 200) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53252197 3))))) 1024)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53252197 4)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53252197 5))))) 204800) (Tropic.Pack.times (Tropic.Pack.plus
                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53252197 4)) 1048576) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53252197 6)))) 25))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53252197 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53252197 0)))) 24) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 53252197 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53252197 1)))) 25)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53252197 2))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53252197 5)))) 204800) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53252197 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 53252197 3)))) 1024))))) 53252197 rfl rfl
                                                have q86 := fun (q1 : @Not (@LE.le (Hy ℝ) _ 1000000 (hnatCast Geo.ballast))) => have q67 := (fun (q65 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 1000000 (hnatCast Geo.ballast))) => q1
                                                  (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ _) (@Tropic.Step.sign_cover q5 _ q65)) :); have q68 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q5 q14 10 _ 53252197 rfl rfl)
                                                  (Classical.byContradiction q67) :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 53252197 10)) q68 (Tropic.Pack.spot (Nat.pow 53252197 12))
                                                  (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q69 q70) :); have q76 := (fun (q59 : ¬Tropic.Cmp q5 q9 q11 q6) => have q62 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                  (Tropic.spot_intro q5 q14 0 q6 53252197 rfl rfl) q59 :); have q63 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53252197 0))) q62 1000000 :);
                                                  have q64 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q61) _ q63 :); (Tropic.Lin.finish q5 q14 true q11 true (Tropic.Pack.spot (Nat.pow 53252197 3))
                                                  (Tropic.spot_intro q5 q14 3 q11 53252197 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                  (Nat.pow 53252197 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 53252197 0)) 1000000)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 53252197 10)) (Tropic.Pack.spot (Nat.pow 53252197 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53252197 9))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53252197 12)) (Tropic.Pack.spot (Nat.pow 53252197 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53252197 11))))))) (Tropic.Pack.times
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53252197 0))) 1000000)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53252197 10)) (Tropic.Pack.spot (Nat.pow 53252197 12))))
                                                  (Tropic.Lin.plus _ _ _ _ _ q64 _ q71) 0 (@Tropic.checked q5 q14 _ 53252197 rfl rfl) q74 :) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 3 q11 53252197 rfl rfl) _ _
                                                  (Tropic.spot_intro q5 q14 0 q6 53252197 rfl rfl) (Classical.byContradiction q76) q79 (Tropic.Mag.rootMark q5 q9) :); have q81 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q14 q9 _
                                                  (@Tropic.Mag.weak q5 q14 q9 q9 q13 _ (Tropic.spot_intro q5 q14 5 q13 53252197 rfl rfl) _ _ q17 (Classical.byContradiction q29) q33 (Tropic.Mag.rootMark q5 q9)) 204800) _
                                                  (Tropic.Mag.times _ _ _ _ q80 1024) :); have q82 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q37 _ q44) _ (Tropic.Mag.plus _ _ _ _ q58 _ q81) :);
                                                  have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q6 53252197 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q10 53252197 rfl rfl) q83 q8 _ q82 q84 :);
                                                  (Tropic.Mag.finish _ _ q85 :)
                                                exact Classical.byContradiction q86)
  have a1 := str.1
  have a2 := epstr.1
  have a3 : (d : ℝˢ)^10000 ≤ N := by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 : (Hy ℝ) := hnatCast d
                                      let q3 := q2 ^ 10000
                                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                      let q7 := Tropic.Step.one q6
                                      have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                      let q10 := Ej 0
                                      let q12 : (Hy ℝ) := hnatCast Geo.n
                                      let q13 := q12 ^ 1048576
                                      let q14 := Q 510000000
                                      let q15 := Ej 75
                                      let q16 := Tropic.Op.sub q6 q10 q15
                                      have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                      let q18 := Tropic.Op.sub q6 1000000 q2
                                      let q19 : (Hy ℝ) := hnatCast N0
                                      let q20 : (Tropic.Basis q6) := { base := 33283934263, env := Tropic.fork q6 11 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q15) fun h =>
                                                                         Tropic.Step.cost q6 q10)) (Tropic.fork q6 3 (fun h => q10) (Tropic.fork q6 4 (fun h => q14) fun h => q13))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h =>
                                                                         Tropic.Op.sub q6 q10 q14) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 q13 q14) fun h => q16)) (Tropic.fork q6 9 (fun h => Tropic.Op.sub q6 q3 (hnatCast N))
                                                                         (Tropic.fork q6 10 (fun h => hnatCast N) fun h => q3)))) (Tropic.fork q6 17 (Tropic.fork q6 14 (Tropic.fork q6 12 (fun h => Tropic.Op.sub q6 (hnatCast N) q15)
                                        (Tropic.fork q6 13 (fun h => q2) fun h => 1000000)) (Tropic.fork q6 15 (fun h => q18) (Tropic.fork q6 16 (fun h => Tropic.Op.sub q6 q2 (hnatCast Geo.ballast)) fun h => hnatCast Geo.ballast)))
                                        (Tropic.fork q6 20 (Tropic.fork q6 18 (fun h => Tropic.Op.sub q6 (hnatCast Geo.ballast) (q19 ^ 200)) (Tropic.fork q6 19 (fun h => q19 ^ 200) fun h => Tropic.Op.sub q6 q19 (q12 ^ 128)))
                                        (Tropic.fork q6 21 (fun h => q12 ^ 128) (Tropic.fork q6 22 (fun h => q19) fun h => q12)))) }
                                      have q21 := Tropic.spot_intro q6 q20 6 (Tropic.Op.sub q6 q10 q14) 33283934263 rfl rfl
                                      have q22 := Tropic.spot_intro q6 q20 4 q14 33283934263 rfl rfl
                                      have q23 := Tropic.spot_intro q6 q20 3 q10 33283934263 rfl rfl
                                      have q24 := Tropic.Lin.radd _ _ _ _ q21 _ _ q22 _ _ q23 (Tropic.Op.subRow q6 q10 q14)
                                      have q25 := Tropic.spot_intro q6 q20 5 q13 33283934263 rfl rfl
                                      have q26 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q20 7 _ 33283934263 rfl rfl) _ _ q22 _ _ q25 (Tropic.Op.subRow q6 q13 q14)
                                      have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q24) _ q26
                                      have q29 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q10 q14)) (Tropic.Op.eqSub q6 q10 q14) (And.left (And.right (Ej_trigger 0)))
                                      have q30 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ q21 (Tropic.Step.of_zero _ _ false q29)
                                      have q31 := Tropic.spot_intro q6 q20 7 (Tropic.Op.sub q6 q13 q14) 33283934263 rfl rfl
                                      have q32 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q13 q14) (@And.right _ _ Geo.n_trigger))
                                      have q33 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33283934263 6)) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 7))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q31 q32)
                                      let q35 := Tropic.Step.zero q6
                                      have q38 := fun (q34 : Tropic.Good q6 true true q13) => have q36 := (Tropic.Step.of_zero q6 q12 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q12 q13 1048575 rfl) (@Tropic.Step.sign_zero q6 q13
                                        (@Tropic.Step.pow_even q6 q12 q13 524288 rfl) q34)) :); (@Iff.mp (0 < q12) (¬Tropic.Good q6 true true q12) (Tropic.Op.ltNot q6 q35 q12) (@And.left _ _ Geo.n_trigger) q36 :)
                                      have q40 := fun (q11 : ¬Tropic.Promo q6 true q13 q10) => have q28 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q27) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 3)))
                                        (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q23 q11) :); (Tropic.Lin.finish q6 q20 true q13 true (Tropic.Pack.spot (Nat.pow 33283934263 5)) (@Tropic.spot_intro q6 _ 5 q13 33283934263 rfl rfl) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 6))
                                                                                           (Tropic.Pack.spot (Nat.pow 33283934263 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 3))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                           (Tropic.Pack.spot (Nat.pow 33283934263 7)) (Tropic.Pack.spot (Nat.pow 33283934263 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 33283934263 5))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                           (Nat.pow 33283934263 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 7))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q33) 0
                                                                                           (@Tropic.checked q6 q20 _ 33283934263 rfl rfl) q38 :)
                                      have q41 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q40)
                                      have q45 := fun (q42 : Tropic.Good q6 false false q13) => have q43 := (Tropic.Step.of_zero q6 q12 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q12 q13 1048575 rfl) q42) :);
                                        (@Iff.mp (0 < q12) (¬Tropic.Good q6 true true q12) (Tropic.Op.ltNot q6 q35 q12) (@And.left _ _ Geo.n_trigger) q43 :)
                                      let q46 := Tropic.Step.two q6
                                      have q47 := Tropic.spot_intro q6 q20 2 (Tropic.Step.cost q6 q10) 33283934263 rfl rfl
                                      have q48 := Tropic.Mag.weak _ _ _ q46 _ _ q23 _ _ q47 (Tropic.Step.cost_lb q6 q10) (Tropic.Step.cmp_link _ q46 _ _ q41 q45) (Tropic.Mag.twoMark q6 q10)
                                      have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 2 _ 33283934263 rfl rfl) (@Tropic.Mag.rootMark q6 _)) _ q48
                                      have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 33283934263 rfl rfl))) _ q49
                                      have q52 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q13 q14) (@And.right _ _ Geo.n_trigger))
                                      have q56 := fun (q51 : ¬Tropic.Cmp q6 q46 q14 q13) => have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 5))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q25 q51)
                                        (Tropic.Pack.spot (Nat.pow 33283934263 7)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q31 q52) :); have q54 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q20 _ q14 _
                                        (@Tropic.Lin.rzNeg q6 q20 _ q26)) _ q53 :); (Tropic.Lin.finish q6 q20 true q14 true (Tropic.Pack.spot (Nat.pow 33283934263 4)) q22 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 7)) (Tropic.Pack.spot (Nat.pow 33283934263 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 33283934263 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 5))) (Tropic.Pack.spot
                                                                                       (Nat.pow 33283934263 7)))) q54 0 (@Tropic.checked q6 q20 _ 33283934263 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 q35 q14) (@And.left _ _
                                        (@Q_large _))) :)
                                      have q59 := fun (q57 : Tropic.Good q6 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q6 true true q14) (Tropic.Op.ltNot q6 q35 q14) (@And.left _ _ (@Q_large _))
                                        (Tropic.Step.of_zero q6 q14 true q57)
                                      have q60 := Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q25 (Classical.byContradiction q56) q59 (Tropic.Mag.twoMark q6 q10)
                                      have q61 := Tropic.Mag.weak _ _ _ q46 _ _ q25 _ _ q23 q41 q45 (Tropic.Mag.twoMark q6 q10)
                                      have q62 := Tropic.spot_intro q6 q20 1 q15 33283934263 rfl rfl
                                      have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 q16 _ (@Tropic.spot_intro q6 q20 8 q16 33283934263 rfl rfl) q15 _ q62 q10 _ q23
                                        (@Tropic.Op.subRow q6 q10 q15))) _ q24
                                      have q65 := Tropic.spot_intro q6 q20 8 q16 33283934263 rfl rfl
                                      have q67 := Tropic.spot_intro q6 q20 0 q7 33283934263 rfl rfl
                                      have q68 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.ofOne _ _ _ q67)
                                      have q69 := Tropic.spot_intro q6 q20 13 q2 33283934263 rfl rfl
                                      have q70 := Tropic.spot_intro q6 q20 11 q3 33283934263 rfl rfl
                                      have q73 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 9 _ 33283934263 rfl rfl) _ _
                                        (@Tropic.spot_intro q6 q20 10 _ 33283934263 rfl rfl) q3 _ q70 (@Tropic.Op.subRow q6 q3 _))) _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 _ _
                                        (@Tropic.spot_intro q6 q20 12 _ 33283934263 rfl rfl) q15 _ q62 _ _ (@Tropic.spot_intro q6 q20 10 _ 33283934263 rfl rfl) (@Tropic.Op.subRow q6 _ q15)))
                                      have q74 := Tropic.Lin.rzPlus _ _ _ q73 _ (@Tropic.Lin.rzPlus q6 q20 _ (@Tropic.Lin.radd q6 q20 q16 _ q65 q15 _ q62 q10 _ q23 (@Tropic.Op.subRow q6 q10 q15)) _ q27)
                                      have q81 := Tropic.spot_intro q6 q20 12 (Tropic.Op.sub q6 (hnatCast N) q15) 33283934263 rfl rfl
                                      have q82 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q15) (@EjN_cast _))
                                      have q83 := @Iff.mp _ (Tropic.Good q6 true true q16) (Tropic.Op.leSub q6 q10 q15) (@And.left _ _ (@Ej_trigger _))
                                      have q84 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33283934263 12)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q81 q82) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 8)))
                                        (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q65 q83)
                                      have q91 := Tropic.spot_intro q6 q20 22 q19 33283934263 rfl rfl
                                      have q92 := Tropic.spot_intro q6 q20 19 (q19 ^ 200 :) 33283934263 rfl rfl
                                      have q95 := Tropic.spot_intro q6 q20 15 q18 33283934263 rfl rfl
                                      have q96 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q20 _ (@Tropic.Lin.rscale q6 q20 _ _ (@Tropic.spot_intro q6 q20 14 _ 33283934263 rfl rfl) q7 _ q67 1 1000000 (@Tropic.Op.castRow q6 1000000)) _
                                        (@Tropic.Lin.radd q6 q20 q18 _ q95 q2 _ q69 _ _ (@Tropic.spot_intro q6 q20 14 _ 33283934263 rfl rfl) (@Tropic.Op.subRow q6 _ q2))) _ (@Tropic.Lin.rzPlus q6 q20 _ (@Tropic.Lin.radd q6 q20 _ _
                                        (@Tropic.spot_intro q6 q20 16 _ 33283934263 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 17 _ 33283934263 rfl rfl) q2 _ q69 (@Tropic.Op.subRow q6 q2 _)) _ (@Tropic.Lin.radd q6 q20 _ _
                                        (@Tropic.spot_intro q6 q20 18 _ 33283934263 rfl rfl) _ _ q92 _ _ (@Tropic.spot_intro q6 q20 17 _ 33283934263 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                                      have q99 := fun (q97 : ¬Tropic.Good q6 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q97)
                                      have q100 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ q67 (Classical.byContradiction q99)
                                      have q101 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 33283934263 0)) q100 1000000
                                      have q102 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q96) _ q101
                                      have q103 := Tropic.spot_intro q6 q20 16 (Tropic.Op.sub q6 q2 (hnatCast Geo.ballast)) 33283934263 rfl rfl
                                      have q104 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 _) dtr)
                                      have q105 := Tropic.spot_intro q6 q20 18 (Tropic.Op.sub q6 (hnatCast Geo.ballast) (q19 ^ 200) :) 33283934263 rfl rfl
                                      have q106 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) Geo.ballast_trigger)
                                      have q111 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.rscale q6 q20 _ _ (@Tropic.spot_intro q6 q20 14 _ 33283934263 rfl rfl) q7 _ q67 1 1000000
                                        (@Tropic.Op.castRow q6 1000000))) _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 q18 _ q95 q2 _ q69 _ _ (@Tropic.spot_intro q6 q20 14 _ 33283934263 rfl rfl) (@Tropic.Op.subRow q6 _ q2)))
                                      have q113 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q67)
                                      have q114 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q113) 9999
                                      have q115 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 75 rfl)
                                      have q116 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q15 q7) (@Iff.refl _) q115
                                      have q119 := Tropic.Lin.rzPlus _ _ _ q73 _ (@Tropic.Lin.rzPlus q6 q20 _ (@Tropic.Lin.radd q6 q20 q16 _ q65 q15 _ q62 q10 _ q23 (@Tropic.Op.subRow q6 q10 q15)) _ (Tropic.Lin.rzNeg _ _ _ q24))
                                      have q124 := fun (q122 : ¬Tropic.Good q6 true false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q6 true true q14) (Tropic.Op.ltNot q6 q35 q14) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q122)
                                      have q125 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ q22 (Classical.byContradiction q124)
                                      have q126 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33283934263 4)) q125 (Tropic.Pack.spot (Nat.pow 33283934263 6)) (@Tropic.Lin.ofGood q6 q20 _ q16 _ _ _ q21
                                        (Tropic.Step.of_zero _ _ false q29))
                                      have q127 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33283934263 12)) (@Tropic.Lin.ofGood q6 q20 _ q16 _ _ _ q81 q82) _ q126
                                      have q137 := Tropic.checked q6 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 0)))) (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 0))) 9999) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33283934263 13)) 10000)
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 33283934263 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 8)))) (Tropic.Pack.times
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 13)))) 10000))))) 33283934263 rfl rfl
                                      have q159 := Tropic.spot_intro q6 q20 23 q12 33283934263 rfl rfl
                                      have q160 := Tropic.spot_intro q6 q20 21 (q12 ^ 128 :) 33283934263 rfl rfl
                                      have q163 := fun (q161 : Tropic.Good q6 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q6 true true q12) (Tropic.Op.ltNot q6 q35 q12) (@And.left _ _ Geo.n_trigger)
                                        (Tropic.Step.of_zero q6 q12 true q161)
                                      have q164 := Tropic.Mag.ofPow _ _ _ _ q159 _ _ q160 _ rfl q163
                                      have q165 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q164) 128000000
                                      have q166 := Tropic.Mag.marked _ _ _ _ _ q47 (Tropic.Mag.rootMark q6 q10)
                                      have q167 := Tropic.Mag.plus _ _ _ _ q165 _ (Tropic.Mag.times _ _ _ _ q166 15625)
                                      have q168 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q6 q20 q10 _ (@Tropic.Mag.negUnit q6 q20 _ (@Tropic.Mag.ofPow q6 q20 q12 _ q159 q13 _ q25 1048576 rfl q163))) 15625
                                      have q169 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q20 q10 _ q48 15625) _ q168
                                      have q172 := Tropic.spot_intro q6 q20 20 (Tropic.Op.sub q6 q19 (q12 ^ 128) :) 33283934263 rfl rfl
                                      have q173 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q19 _) Geo.N0_trigger)
                                      have q185 := Tropic.checked q6 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 0)))) (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33283934263 0)) 64) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 33283934263 13)) 10000) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 11)))) 64) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 33283934263 22)) 200) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 19)))) 640000))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
                                        (Tropic.Pack.spot (Nat.pow 33283934263 23)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 21)))) 128000000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 33283934263 2))) 15625)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 33283934263 3)))) 15625) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33283934263 23)) 1048576) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 33283934263 5))))) 15625)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 33283934263 0)))) 63) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 5)))) 15625)
                                        (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 1)))) 64))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 8)))) 64) (Tropic.Pack.times (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 33283934263 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 13)))) 640000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 33283934263 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 15)))) 640000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 21)) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 33283934263 22)))) 128000000)))))) 33283934263 rfl rfl
                                      have q195 := Tropic.checked q6 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 0)))) (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 2))) (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 33283934263 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 5)) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 33283934263 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 5))))
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 1)))))))) 33283934263 rfl rfl
                                      have q197 := fun (q1 : ¬q3 ≤ hnatCast N) => have q77 := (fun (q75 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q3 (hnatCast N))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q3 _)
                                        (@Tropic.Step.sign_cover q6 _ q75)) :); have q78 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q6 q20 9 _ 33283934263 rfl rfl) (Classical.byContradiction q77) :); have q87 := (fun
                                        (q72 : ¬Tropic.Cmp q6 q46 q13 q3) => have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 11))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q70 q72)
                                        (Tropic.Pack.spot (Nat.pow 33283934263 9)) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q74) _ q79 :); have q85 := (Tropic.Lin.plus _ _ _ _ _ q80 _
                                        (Tropic.Lin.plus _ _ _ _ _ q84 _ q33) :); (Tropic.Lin.finish q6 q20 true q13 true (Tropic.Pack.spot (Nat.pow 33283934263 5)) q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 9)) (Tropic.Pack.spot (Nat.pow 33283934263 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 33283934263 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 12)) (Tropic.Pack.spot (Nat.pow 33283934263 1))) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 33283934263 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 8)) (Tropic.Pack.spot (Nat.pow 33283934263 1)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 6)) (Tropic.Pack.spot
                                        (Nat.pow 33283934263 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 7)) (Tropic.Pack.spot
                                        (Nat.pow 33283934263 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 5))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 11))) (Tropic.Pack.spot
                                        (Nat.pow 33283934263 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 8)))) (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 33283934263 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 7)))))) q85 0 (@Tropic.checked q6 q20 _ 33283934263 rfl rfl) q38 :) :); have q89 := (fun
                                        (q71 : Tropic.Good q6 false false q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q87) q45 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 q2 q3 9999 rfl) q71) :);
                                        have q90 := (Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.ofPow _ _ _ _ q69 _ _ q70 _ rfl q89) :); have q145 := (fun (q143 : Tropic.Good q6 true true q2) => Tropic.Step.cmp_link _ _ _ _
                                        (Classical.byContradiction q87) q45 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 q2 q3 9999 rfl) (@Tropic.Step.sign_zero q6 q2 (@trop_hnatCast _) q143)) :); have q187 := (fun
                                        (q66 : Tropic.Cmp q6 q46 q15 q16) => have q117 := (Tropic.Mag.weak _ _ _ _ _ _ q62 _ _ q65 q66 (Tropic.Step.cmp_z _ _ _ _ q116) (Tropic.Mag.twoMark q6 q10) :); have q130 := (fun
                                        (q128 : Tropic.Good q6 true false q16) => Tropic.Step.cmp_link _ _ _ _ q66 (Tropic.Step.cmp_z _ _ _ _ q116) (Tropic.Step.sign_zero _ _ q128 q83) :); have q132 := (fun
                                        (q118 : ¬Tropic.Cmp q6 q46 q16 q3) => have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 11))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q70 q118)
                                        (Tropic.Pack.spot (Nat.pow 33283934263 9)) (@Tropic.Lin.ofGood q6 q20 _ q16 _ _ _ (@Tropic.spot_intro q6 q20 9 _ 33283934263 rfl rfl) (Classical.byContradiction q77)) :);
                                        have q121 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q119) _ q120 :); (Tropic.Lin.finish q6 q20 true q16 false (Tropic.Pack.spot (Nat.pow 33283934263 8)) q65 (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 9)) (Tropic.Pack.spot (Nat.pow 33283934263 10)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 12)) (Tropic.Pack.spot
                                        (Nat.pow 33283934263 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 8))
                                        (Tropic.Pack.spot (Nat.pow 33283934263 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 33283934263 6)) (Tropic.Pack.spot (Nat.pow 33283934263 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 3))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 33283934263 11))) (Tropic.Pack.spot (Nat.pow 33283934263 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 12)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 4))
                                        (Tropic.Pack.spot (Nat.pow 33283934263 6))))) (Tropic.Lin.plus _ _ _ _ _ q121 _ q127) 0 (@Tropic.checked q6 q20 _ 33283934263 rfl rfl) q130 :) :); have q133 := (Tropic.Step.cmp_link _ _ _ _ q66
                                        (Tropic.Step.cmp_z _ _ _ _ q116) :); have q134 := (Tropic.Mag.weak _ _ _ _ _ _ q65 _ _ q70 (Classical.byContradiction q132) q133 (Tropic.Mag.twoMark q6 q10) :); have q139 := (fun
                                        (q112 : Tropic.Cmp q6 q46 q2 q7) => have q135 := (Tropic.Mag.plus _ _ _ _ q134 _ (@Tropic.Mag.times q6 q20 q10 _ (@Tropic.Mag.weak q6 q20 q10 q46 q2 _ q69 q7 _ q67 q112 q89
                                        (Tropic.Mag.twoMark q6 q10)) 10000) :); have q136 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q114 _ q90) _ (Tropic.Mag.plus _ _ _ _ q117 _ q135) :);
                                        have q138 := (Tropic.Mag.forceOut _ _ _ _ _ _ q67 _ _ q62 q116 q9 _ q136 q137 :); (Tropic.Mag.finish _ _ q138 :) :); have q140 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 33283934263 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q67 q139) 1000000 :); have q147 := (fun (q110 : ¬Tropic.Cmp q6 q46 q2 q18) => have q141 := (Tropic.Lin.plus _ _ _ _ _ q140
                                        (Tropic.Pack.spot (Nat.pow 33283934263 15)) (Tropic.Lin.ofSmall _ _ true _ false _ _ q95 q110) :); have q142 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q111) _ q141 :);
                                        (Tropic.Lin.finish q6 q20 true q2 true (Tropic.Pack.spot (Nat.pow 33283934263 13)) q69 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 33283934263 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33283934263 0)) 1000000)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 33283934263 15)) (Tropic.Pack.spot (Nat.pow 33283934263 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 14)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 33283934263 0))) 1000000) (Tropic.Pack.spot (Nat.pow 33283934263 15)))) q142 0 (@Tropic.checked q6 q20 _ 33283934263 rfl rfl) q145 :) :); have q150 := (fun
                                        (q109 : Tropic.Good q6 true false q18) => have q148 := (Tropic.Step.sign_zero _ _ q109 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ q2) a0) :); (Tropic.Step.cmp_link _ _ _ _
                                        (Classical.byContradiction q147) q89 q148 :) :); have q152 := (fun (q94 : (¬Tropic.Cmp q6 q46 q18 (q19 ^ 200) :)) => have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 33283934263 19))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q92 q94) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 18))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q105 q106) :);
                                        have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 16))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q103 q104) _ q107 :); (Tropic.Lin.finish q6 q20 true q18 false
                                        (Tropic.Pack.spot (Nat.pow 33283934263 15)) q95 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 33283934263 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33283934263 0)) 1000000))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33283934263 15))
                                        (Tropic.Pack.spot (Nat.pow 33283934263 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 33283934263 16)) (Tropic.Pack.spot (Nat.pow 33283934263 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 33283934263 18)) (Tropic.Pack.spot (Nat.pow 33283934263 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 17)))))) (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 33283934263 0)) 1000000)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 16))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 19)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 18)))))) (Tropic.Lin.plus _ _ _ _ _ q102 _ q108) 0 (@Tropic.checked q6 q20 _ 33283934263 rfl rfl) q150 :) :);
                                        have q153 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q147) q89 :); have q155 := (fun (q93 : Tropic.Good q6 false false q19) => Tropic.Step.cmp_link _ _ _ _
                                        (Classical.byContradiction q152) q153 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 q19 _ 199 rfl) q93) :); have q156 := (Tropic.Mag.ofUnit _ _ q10 _
                                        (Tropic.Mag.ofPow _ _ _ _ q91 _ _ q92 _ rfl q155) :); have q157 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q90 64) _ (Tropic.Mag.times _ _ _ _ q156 640000) :);
                                        have q158 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q68 64) _ q157 :); have q170 := (Tropic.Mag.plus _ _ _ _ q158 _ (Tropic.Mag.plus _ _ _ _ q167 _ q169) :); have q178 := (fun
                                        (q176 : Tropic.Good q6 true true q19) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q152) q153 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 q19 _ 199 rfl) (@Tropic.Step.sign_zero q6 q19
                                        (@trop_hnatCast N0) q176)) :); have q180 := (fun (q171 : (¬Tropic.Cmp q6 q46 q19 (q12 ^ 128) :)) => have q174 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 21)))
                                        (Tropic.Lin.ofSmall _ _ true _ true _ _ q160 q171) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 20))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q172 q173) :);
                                        have q175 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q20 _ q19 _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 20 _ 33283934263 rfl rfl) _ _ q160 q19 _ q91
                                        (@Tropic.Op.subRow q6 q19 _))) _ q174 :); (Tropic.Lin.finish q6 q20 true q19 true (Tropic.Pack.spot (Nat.pow 33283934263 22)) q91 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 33283934263 20)) (Tropic.Pack.spot (Nat.pow 33283934263 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 22)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 33283934263 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 20))))) q175 0 (@Tropic.checked q6 q20 _ 33283934263 rfl rfl) q178 :) :);
                                        have q181 := (Tropic.Mag.weak _ _ _ _ _ _ q91 _ _ q160 (Classical.byContradiction q180) q155 (Tropic.Mag.twoMark q6 q10) :); have q182 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q20 q10 _
                                        (@Tropic.Mag.weak q6 q20 q10 q46 q18 _ q95 _ _ q92 (Classical.byContradiction q152) q153 (Tropic.Mag.twoMark q6 q10)) 640000) _ (Tropic.Mag.times _ _ _ _ q181 128000000) :);
                                        have q183 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q20 q10 _ (@Tropic.Mag.times q6 q20 q10 _ q134 64) _ (@Tropic.Mag.times q6 q20 q10 _ (@Tropic.Mag.weak q6 q20 q10 q46 q2 _ q69 q18 _ q95
                                        (Classical.byContradiction q147) q89 (Tropic.Mag.twoMark q6 q10)) 640000)) _ q182 :); have q184 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q20 q10 _ (@Tropic.Mag.times q6 q20 q10 _
                                        (@Tropic.Mag.strong q6 q20 q10 q10 q7 _ q67 q15 _ q62 q116 q9) 63) _ (@Tropic.Mag.plus q6 q20 q10 _ (@Tropic.Mag.times q6 q20 q10 _ q61 15625) _ (@Tropic.Mag.times q6 q20 q10 _ q117 64))) _ q183 :);
                                        have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _ q67 _ _ q62 q116 q9 _ (Tropic.Mag.plus _ _ _ _ q170 _ q184) q185 :); (Tropic.Mag.finish _ _ q186 :) :);
                                        have q188 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q65 q187 :); have q189 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q15 _ q64) (Tropic.Pack.spot (Nat.pow 33283934263 8)) q188 :);
                                        have q192 := (fun (q63 : ¬Tropic.Cmp q6 q46 q15 q14) => have q190 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 4)))
                                        (Tropic.Lin.ofSmall _ _ false _ true _ _ q22 q63) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 6))) (Tropic.Lin.ofGood _ _ false q15 true _ _ q21 q29) :);
                                        (Tropic.Lin.finish q6 q20 false q15 true (Tropic.Pack.spot (Nat.pow 33283934263 1)) q62 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 33283934263 8)) (Tropic.Pack.spot (Nat.pow 33283934263 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 3))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 33283934263 6)) (Tropic.Pack.spot (Nat.pow 33283934263 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 3))))) (Tropic.Pack.spot (Nat.pow 33283934263 8)))
                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33283934263 6))))) (Tropic.Lin.plus _ _ _ _ _ q189 _ q190) 0
                                        (@Tropic.checked q6 q20 _ 33283934263 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q116) :) :); have q193 := (Tropic.Mag.weak _ _ _ _ _ _ q62 _ _ q22 (Classical.byContradiction q192)
                                        (Tropic.Step.cmp_z _ _ _ _ q116) (Tropic.Mag.twoMark q6 q10) :); have q194 := (Tropic.Mag.plus _ _ _ _ q60 _ (Tropic.Mag.plus _ _ _ _ q61 _ q193) :);
                                        have q196 := (Tropic.Mag.forceOut _ _ _ _ _ _ q67 _ _ q62 q116 q9 _ (Tropic.Mag.plus _ _ _ _ q50 _ q194) q195 :); (Tropic.Mag.finish _ _ q196 :)
                                      exact Classical.byContradiction q197)
  have a4 : (((Transfer.Prog.read ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).G) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty i) (fixed ℕ) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Inv.Scale) (q3 : Rep q1 i q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale) (fixed Inv.Scale) _ i _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.G) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Inv.Scale) q6 :)
                   exact Transfer.doneClose _ _ q8))) : ℕˢ) : ℝˢ)^10000 ≤ N := by rw [G]; (set_option backward.isDefEq.respectTransparency false in
                                                                                           let q2 : (Hy ℝ) := hnatCast Drum.G
                                                                                           let q3 := q2 ^ 10000
                                                                                           have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                           let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                           have q8 := fun (q4 : Tropic.Good q6 false false (Tropic.Step.one q6)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                                                                           let q9 := Ej 55
                                                                                           have q10 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 55 rfl)
                                                                                           have q11 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) q9 (Tropic.Step.one q6)) (@Iff.refl _) q10
                                                                                           let q12 := Tropic.Step.two q6
                                                                                           let q13 := Ej 75
                                                                                           let q14 := Q 510000000
                                                                                           let q15 : (Hy ℝ) := hnatCast Geo.n
                                                                                           let q16 := q15 ^ 1048576
                                                                                           let q17 := Tropic.Op.sub q6 (Ej 0) q13
                                                                                           let q18 : (Tropic.Basis q6) := { base := 60009, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h =>
                                                                                                                              Tropic.Step.one q6) fun h => q13) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q9) fun h => q9))
                                                                                                                              (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q14) fun h => q16) (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6
                                                                                                                              (Ej 0) q9) fun h => Ej 0))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Op.sub q6
                                                                                             (Ej 0) q14) fun h => q17) (Tropic.fork q6 10 (fun h => Tropic.Op.sub q6 q16 q14) fun h => Tropic.Op.sub q6 q3 (hnatCast N))) (Tropic.fork q6 13
                                                                                             (Tropic.fork q6 12 (fun h => hnatCast N) fun h => q3) (Tropic.fork q6 14 (fun h => Tropic.Op.sub q6 (hnatCast N) q13) (Tropic.fork q6 15 (fun h =>
                                                                                             Tropic.Op.sub q6 q2 q9) fun h => q2)))) }
                                                                                           have q19 := Tropic.spot_intro q6 q18 2 (Tropic.Step.cost q6 q9) 60009 rfl rfl
                                                                                           have q20 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q6 q18 3 q9 60009 rfl rfl) _ _ q19 (Tropic.Step.cost_lb q6 q9)
                                                                                             (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Mag.twoMark q6 q9)
                                                                                           have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 2 _ 60009 rfl rfl) (@Tropic.Mag.rootMark q6 _)) _ q20
                                                                                           have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 _ 60009 rfl rfl))) _ q21
                                                                                           have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 6 _ 60009 rfl rfl) q9 _
                                                                                             (Tropic.spot_intro q6 q18 3 q9 60009 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 7 _ 60009 rfl rfl) (@Tropic.Op.subRow q6 _ q9)) _
                                                                                             (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 8 _ 60009 rfl rfl) q14 _
                                                                                             (Tropic.spot_intro q6 q18 4 q14 60009 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 7 _ 60009 rfl rfl) (@Tropic.Op.subRow q6 _ q14)))
                                                                                           have q27 := Tropic.spot_intro q6 q18 6 (Tropic.Op.sub q6 (Ej 0) q9) 60009 rfl rfl
                                                                                           have q28 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Ej 0) q9)) (Tropic.Op.leSub q6 (Ej 0) q9) (@And.left _ _ (@Ej_trigger _))
                                                                                           have q29 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 (Ej 0) q14)) (Tropic.Op.eqSub q6 (Ej 0) q14) (And.left (And.right
                                                                                             (Ej_trigger 0)))
                                                                                           have q30 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q6 q18 8 _ 60009 rfl rfl) (Tropic.Step.of_zero _ _ false q29)
                                                                                           have q31 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 6))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q27 q28)
                                                                                             (Tropic.Pack.spot (Nat.pow 60009 8)) q30
                                                                                           have q33 := fun (q23 : ¬Tropic.Promo q6 true q14 q9) => have q25 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                             (Tropic.spot_intro q6 q18 3 q9 60009 rfl rfl) q23 :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q24)
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 3))) q25 :);
                                                                                             (Tropic.Lin.finish q6 q18 true q14 true (Tropic.Pack.spot (Nat.pow 60009 4)) (Tropic.spot_intro q6 q18 4 q14 60009 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60009 6)) (Tropic.Pack.spot
                                                                                                (Nat.pow 60009 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                (Tropic.Pack.spot (Nat.pow 60009 8)) (Tropic.Pack.spot (Nat.pow 60009 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 7))))))
                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 6)))
                                                                                                (Tropic.Pack.spot (Nat.pow 60009 8)))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q31) 0 (@Tropic.checked q6 q18 _ 60009 rfl rfl) (@Iff.mp _ _
                                                                                             (@Tropic.Op.ltNot q6 _ q14) (@And.left _ _ (@Q_large _))) :)
                                                                                           have q34 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q33)
                                                                                           let q36 := Tropic.Step.zero q6
                                                                                           have q38 := fun (q35 : Tropic.Good q6 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q6 true true q14) (Tropic.Op.ltNot q6 q36 q14)
                                                                                             (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q14 true q35)
                                                                                           have q39 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q6 q18 4 q14 60009 rfl rfl) _ _ (Tropic.spot_intro q6 q18 3 q9 60009 rfl rfl) q34 q38
                                                                                             (Tropic.Mag.twoMark q6 q9)
                                                                                           have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 q17 _ (@Tropic.spot_intro q6 q18 9 q17 60009 rfl rfl) q13 _
                                                                                             (Tropic.spot_intro q6 q18 1 q13 60009 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 7 _ 60009 rfl rfl) (@Tropic.Op.subRow q6 _ q13))) _
                                                                                             (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 10 _ 60009 rfl rfl) q14 _
                                                                                             (Tropic.spot_intro q6 q18 4 q14 60009 rfl rfl) q16 _ (Tropic.spot_intro q6 q18 5 q16 60009 rfl rfl) (@Tropic.Op.subRow q6 q16 q14)))
                                                                                           have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 8 _ 60009 rfl rfl) q14 _
                                                                                             (Tropic.spot_intro q6 q18 4 q14 60009 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 7 _ 60009 rfl rfl) (@Tropic.Op.subRow q6 _ q14)) _ q41
                                                                                           have q43 := Tropic.Lin.ofGood _ _ false q13 true _ _ (@Tropic.spot_intro q6 q18 8 _ 60009 rfl rfl) q29
                                                                                           have q44 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q13 _ q42) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 8))) q43
                                                                                           have q46 := Tropic.spot_intro q6 q18 0 (Tropic.Step.one q6) 60009 rfl rfl
                                                                                           have q47 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.ofOne _ _ _ q46)
                                                                                           have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 11 _ 60009 rfl rfl) _ _
                                                                                             (@Tropic.spot_intro q6 q18 12 _ 60009 rfl rfl) q3 _ (Tropic.spot_intro q6 q18 13 q3 60009 rfl rfl) (@Tropic.Op.subRow q6 q3 _))) _
                                                                                             (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 14 _ 60009 rfl rfl) q13 _
                                                                                             (Tropic.spot_intro q6 q18 1 q13 60009 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 12 _ 60009 rfl rfl) (@Tropic.Op.subRow q6 _ q13)))
                                                                                           have q51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 8 _ 60009 rfl rfl) q14 _
                                                                                             (Tropic.spot_intro q6 q18 4 q14 60009 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 7 _ 60009 rfl rfl) (@Tropic.Op.subRow q6 _ q14))) _
                                                                                             (@Tropic.Lin.rzPlus q6 q18 _ (@Tropic.Lin.radd q6 q18 q17 _ (Tropic.spot_intro q6 q18 9 q17 60009 rfl rfl) q13 _
                                                                                             (Tropic.spot_intro q6 q18 1 q13 60009 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 7 _ 60009 rfl rfl) (@Tropic.Op.subRow q6 _ q13)) _
                                                                                             (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 10 _ 60009 rfl rfl) q14 _ (Tropic.spot_intro q6 q18 4 q14 60009 rfl rfl) q16 _
                                                                                             (Tropic.spot_intro q6 q18 5 q16 60009 rfl rfl) (@Tropic.Op.subRow q6 q16 q14)))
                                                                                           have q52 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q50 _ q51)
                                                                                           have q59 := Tropic.spot_intro q6 q18 14 (Tropic.Op.sub q6 (hnatCast N) q13) 60009 rfl rfl
                                                                                           have q60 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q13) (@EjN_cast _))
                                                                                           have q61 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 60009 14)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q59 q60) (Tropic.Pack.spot
                                                                                             (Nat.pow 60009 8)) (@Tropic.Lin.ofGood q6 q18 _ q17 _ _ _ (@Tropic.spot_intro q6 q18 8 _ 60009 rfl rfl) (Tropic.Step.of_zero _ _ false q29))
                                                                                           have q62 := Tropic.Lin.ofGood _ _ true q17 false _ _ (Tropic.spot_intro q6 q18 5 q16 60009 rfl rfl) (Tropic.Step.pow_even q6 q15 q16 524288 rfl)
                                                                                           have q63 := Tropic.spot_intro q6 q18 10 (Tropic.Op.sub q6 q16 q14) 60009 rfl rfl
                                                                                           have q64 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q16 q14) (@And.right _ _ Geo.n_trigger))
                                                                                           have q65 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 60009 5)) q62 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 10)))
                                                                                             (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q63 q64)
                                                                                           have q68 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 55) 75 rfl)
                                                                                           have q69 := @Iff.mp _ (¬Tropic.Cmp q6 q9 q13 (Tropic.Step.one q6)) (@Iff.refl _) q68
                                                                                           have q79 := Tropic.Mag.marked _ _ _ _ _ q19 (Tropic.Mag.rootMark q6 q9)
                                                                                           have q81 := Tropic.Mag.times _ _ _ _ q79 10000
                                                                                           have q86 := Tropic.spot_intro q6 q18 15 (Tropic.Op.sub q6 q2 q9) 60009 rfl rfl
                                                                                           have q87 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 q9) (@EjN_cast _))
                                                                                           have q98 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60009 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 60009 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60009 0)) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 60009 16)) 10000) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 13)))) (Tropic.Pack.times
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 2))) 10000))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                                                             (Tropic.Pack.spot (Nat.pow 60009 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 3)))) 10000) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                             (Nat.pow 60009 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                             (Nat.pow 60009 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 9)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                             (Nat.pow 60009 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 16)))) 10000))))) 60009 rfl rfl
                                                                                           have q103 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q16 q14)) (Tropic.Op.eqSub q6 q16 q14) (@And.right _ _ Geo.n_trigger)
                                                                                           have q116 := fun (q113 : Tropic.Good q6 true true q16) => have q114 := (Tropic.Step.of_zero q6 q15 true (@Iff.mp _ _
                                                                                             (@Tropic.Step.pow_zero_link q6 q15 q16 1048575 rfl) (@Tropic.Step.sign_zero q6 q16 (Tropic.Step.pow_even q6 q15 q16 524288 rfl) q113)) :);
                                                                                             (@Iff.mp (0 < q15) (¬Tropic.Good q6 true true q15) (Tropic.Op.ltNot q6 q36 q15) (@And.left _ _ Geo.n_trigger) q114 :)
                                                                                           have q118 := fun (q109 : ¬Tropic.Cmp q6 q12 q16 q14) => have q110 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                             (Tropic.spot_intro q6 q18 4 q14 60009 rfl rfl) q109 :); have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 60009 4))) q110 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 10))) (@Tropic.Lin.ofGood q6 q18 _ q16 _ _ _ q63 q64) :);
                                                                                             have q112 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q16 _ (@Tropic.Lin.radd q6 q18 _ _ q63 q14 _
                                                                                             (Tropic.spot_intro q6 q18 4 q14 60009 rfl rfl) q16 _ (Tropic.spot_intro q6 q18 5 q16 60009 rfl rfl) (@Tropic.Op.subRow q6 q16 q14))) _ q111 :);
                                                                                             (Tropic.Lin.finish q6 q18 true q16 true (Tropic.Pack.spot (Nat.pow 60009 5)) (Tropic.spot_intro q6 q18 5 q16 60009 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60009 10)) (Tropic.Pack.spot (Nat.pow 60009 4))) (Tropic.Pack.swap
                                                                                                (Tropic.Pack.spot (Nat.pow 60009 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 4))) (Tropic.Pack.swap
                                                                                                (Tropic.Pack.spot (Nat.pow 60009 10))))) q112 0 (@Tropic.checked q6 q18 _ 60009 rfl rfl) q116 :)
                                                                                           have q122 := fun (q119 : Tropic.Good q6 false false q16) => have q120 := (Tropic.Step.of_zero q6 q15 true (@Iff.mp _ _
                                                                                             (@Tropic.Step.pow_zero_link q6 q15 q16 1048575 rfl) q119) :);
                                                                                             (@Iff.mp (0 < q15) (¬Tropic.Good q6 true true q15) (Tropic.Op.ltNot q6 q36 q15) (@And.left _ _ Geo.n_trigger) q120 :)
                                                                                           have q123 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 5 q16 60009 rfl rfl) _ _ (Tropic.spot_intro q6 q18 4 q14 60009 rfl rfl)
                                                                                             (Classical.byContradiction q118) q122 (Tropic.Mag.twoMark q6 q9)
                                                                                           have q125 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60009 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 60009 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60009 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 60009 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60009 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 3))))))
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60009 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 4)))) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60009 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                             (Nat.pow 60009 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 5)))))))) 60009 rfl rfl
                                                                                           have q127 := fun (q1 : ¬q3 ≤ hnatCast N) => have q56 := (fun (q54 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q3 (hnatCast N))) => q1
                                                                                             (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q3 _) (@Tropic.Step.sign_cover q6 _ q54)) :); have q57 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _
                                                                                             (@Tropic.spot_intro q6 q18 11 _ 60009 rfl rfl) (Classical.byContradiction q56) :); have q100 := (fun (q45 : Tropic.Cmp q6 q12 q13 q17) =>
                                                                                             have q72 := (fun (q67 : Tropic.Good q6 true false q17) => have q70 := (Tropic.Step.sign_zero _ _ q67 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ q13)
                                                                                             (@And.left _ _ (@Ej_trigger _))) :); (Tropic.Step.cmp_link _ _ _ _ q45 (Tropic.Step.cmp_z _ _ _ _ q69) q70 :) :); have q74 := (fun
                                                                                             (q49 : ¬Tropic.Cmp q6 q12 q17 q3) => have q53 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 13 q3 60009 rfl rfl) q49 :);
                                                                                             have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 13))) q53 (Tropic.Pack.spot (Nat.pow 60009 11)) q57 :);
                                                                                             have q66 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q52 _ q58) _ (Tropic.Lin.plus _ _ _ _ _ q61 _ q65) :);
                                                                                             (Tropic.Lin.finish q6 q18 true q17 false (Tropic.Pack.spot (Nat.pow 60009 9)) (Tropic.spot_intro q6 q18 9 q17 60009 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60009 11))
                                                                                             (Tropic.Pack.spot (Nat.pow 60009 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 13))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60009 14)) (Tropic.Pack.spot (Nat.pow 60009 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 60009 12)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60009 8))
                                                                                             (Tropic.Pack.spot (Nat.pow 60009 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60009 9)) (Tropic.Pack.spot (Nat.pow 60009 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 60009 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60009 10)) (Tropic.Pack.spot (Nat.pow 60009 4)))
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 5))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 13)))
                                                                                             (Tropic.Pack.spot (Nat.pow 60009 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60009 14)) (Tropic.Pack.spot
                                                                                             (Nat.pow 60009 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60009 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 10)))))) q66 0
                                                                                             (@Tropic.checked q6 q18 _ 60009 rfl rfl) q72 :) :); have q75 := (Tropic.Step.cmp_link _ _ _ _ q45 (Tropic.Step.cmp_z _ _ _ _ q69) :);
                                                                                             have q77 := (fun (q48 : Tropic.Good q6 false false q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q74) q75 (@Iff.mpr _ _
                                                                                             (@Tropic.Step.pow_zero_link q6 q2 q3 9999 rfl) q48) :); have q78 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q18 16 q2 60009 rfl rfl) _ _
                                                                                             (Tropic.spot_intro q6 q18 13 q3 60009 rfl rfl) _ rfl q77 :); have q80 := (Tropic.Mag.ofUnit _ _ q9 _ q78 :);
                                                                                             have q82 := (Tropic.Mag.plus _ _ _ _ q47 _ (Tropic.Mag.plus _ _ _ _ q80 _ q81) :); have q83 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                             (Tropic.spot_intro q6 q18 9 q17 60009 rfl rfl) _ _ (Tropic.spot_intro q6 q18 13 q3 60009 rfl rfl) (Classical.byContradiction q74) q75
                                                                                             (Tropic.Mag.twoMark q6 q9) :); have q92 := (fun (q90 : Tropic.Good q6 true true q2) => Tropic.Step.cmp_link _ _ _ _
                                                                                             (Classical.byContradiction q74) q75 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 q2 q3 9999 rfl) (@Tropic.Step.sign_zero q6 q2
                                                                                             (@trop_hnatCast _) q90)) :); have q94 := (fun (q84 : ¬Tropic.Cmp q6 q12 q2 q9) => have q85 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                             (Tropic.spot_intro q6 q18 3 q9 60009 rfl rfl) q84 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 60009 3))) q85 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 15))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q86 q87) :);
                                                                                             have q89 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q2 _ (@Tropic.Lin.radd q6 q18 _ _
                                                                                             (@Tropic.spot_intro q6 q18 15 _ 60009 rfl rfl) q9 _ (Tropic.spot_intro q6 q18 3 q9 60009 rfl rfl) q2 _
                                                                                             (Tropic.spot_intro q6 q18 16 q2 60009 rfl rfl) (@Tropic.Op.subRow q6 q2 q9))) _ q88 :); (Tropic.Lin.finish q6 q18 true q2 true (Tropic.Pack.spot
                                                                                             (Nat.pow 60009 16)) (Tropic.spot_intro q6 q18 16 q2 60009 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                             (Nat.pow 60009 15)) (Tropic.Pack.spot (Nat.pow 60009 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 16)))) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 15))))) q89 0
                                                                                             (@Tropic.checked q6 q18 _ 60009 rfl rfl) q92 :) :); have q95 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 16 q2 60009 rfl rfl) _ _
                                                                                             (Tropic.spot_intro q6 q18 3 q9 60009 rfl rfl) (Classical.byContradiction q94) q77 (Tropic.Mag.twoMark q6 q9) :);
                                                                                             have q96 := (Tropic.Mag.plus _ _ _ _ q83 _ (Tropic.Mag.times _ _ _ _ q95 10000) :); have q97 := (Tropic.Mag.plus _ _ _ _
                                                                                             (@Tropic.Mag.plus q6 q18 q9 _ (@Tropic.Mag.times q6 q18 q9 _ q20 10000) _ (@Tropic.Mag.weak q6 q18 q9 q12 q13 _
                                                                                             (Tropic.spot_intro q6 q18 1 q13 60009 rfl rfl) q17 _ (Tropic.spot_intro q6 q18 9 q17 60009 rfl rfl) q45 (Tropic.Step.cmp_z _ _ _ _ q69)
                                                                                             (Tropic.Mag.twoMark q6 q9))) _ q96 :); have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ (Tropic.spot_intro q6 q18 1 q13 60009 rfl rfl) q69 q8 _
                                                                                             (Tropic.Mag.plus _ _ _ _ q82 _ q97) q98 :); (Tropic.Mag.finish _ _ q99 :) :); have q101 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                             (Tropic.spot_intro q6 q18 9 q17 60009 rfl rfl) q100 :); have q107 := (fun (q40 : ¬Tropic.Cmp q6 q12 q13 q16) =>
                                                                                             have q102 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q18 5 q16 60009 rfl rfl) q40 :); have q104 := (Tropic.Lin.plus _ _ _ _
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 5))) q102 (Tropic.Pack.spot (Nat.pow 60009 10)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q63 q103) :);
                                                                                             have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 60009 9)) q101 _ q104 :); (Tropic.Lin.finish q6 q18 false q13 true
                                                                                             (Tropic.Pack.spot (Nat.pow 60009 1)) (Tropic.spot_intro q6 q18 1 q13 60009 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60009 8)) (Tropic.Pack.spot (Nat.pow 60009 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 60009 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60009 9)) (Tropic.Pack.spot
                                                                                             (Nat.pow 60009 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                             (Tropic.Pack.spot (Nat.pow 60009 10)) (Tropic.Pack.spot (Nat.pow 60009 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 5)))))))
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60009 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60009 9)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 60009 5))) (Tropic.Pack.spot (Nat.pow 60009 10))))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q105) 0
                                                                                             (@Tropic.checked q6 q18 _ 60009 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q69) :) :); have q108 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                             (Tropic.spot_intro q6 q18 1 q13 60009 rfl rfl) _ _ (Tropic.spot_intro q6 q18 5 q16 60009 rfl rfl) (Classical.byContradiction q107)
                                                                                             (Tropic.Step.cmp_z _ _ _ _ q69) (Tropic.Mag.twoMark q6 q9) :); have q124 := (Tropic.Mag.plus _ _ _ _ q39 _
                                                                                             (Tropic.Mag.plus _ _ _ _ q108 _ q123) :); have q126 := (Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _
                                                                                             (Tropic.spot_intro q6 q18 1 q13 60009 rfl rfl) q69 q8 _ (Tropic.Mag.plus _ _ _ _ q22 _ q124) q125 :); (Tropic.Mag.finish _ _ q126 :)
                                                                                           exact Classical.byContradiction q127)
  have a5 := eps_N
  have a6 : (N : ℝˢ)^10000 ≤ n := by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 : (Hy ℝ) := hnatCast N
                                      let q3 := q2 ^ 10000
                                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                      let q7 := Tropic.Step.one q6
                                      have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                      let q12 := Tropic.Step.two q6
                                      let q13 := Q 1000000000
                                      let q14 : (Tropic.Basis q6) := { base := 60007, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q13) fun h => q2)) (Tropic.fork q6 3 (fun h => q3)
                                                                         (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 (Ej 75)) fun h => Ej 75))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Q 510000001) (Tropic.fork q6 7 (fun h =>
                                        Tropic.Step.cost q6 (Q 510000001)) fun h => Tropic.Op.sub q6 q3 (hnatCast n))) (Tropic.fork q6 9 (fun h => hnatCast n) (Tropic.fork q6 10 (fun h => Tropic.Op.sub q6 (hnatCast n) q13) fun h =>
                                        Tropic.Op.sub q6 q2 (Ej 75)))) }
                                      have q15 := Tropic.spot_intro q6 q14 8 (Tropic.Op.sub q6 q3 (hnatCast n)) 60007 rfl rfl
                                      have q16 := Tropic.spot_intro q6 q14 9 (hnatCast n) 60007 rfl rfl
                                      have q17 := Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ (Tropic.spot_intro q6 q14 3 q3 60007 rfl rfl) (Tropic.Op.subRow q6 q3 (hnatCast n))
                                      have q18 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 10 _ 60007 rfl rfl) q13 _ (@Tropic.spot_intro q6 q14 1 q13 60007 rfl rfl) _ _ q16 (@Tropic.Op.subRow q6 _ q13))
                                      have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
                                      have q26 := Tropic.spot_intro q6 q14 10 (Tropic.Op.sub q6 (hnatCast n) q13) 60007 rfl rfl
                                      have q27 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q13) (@QN_cast _))
                                      have q31 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 1000000000 rfl
                                      have q32 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 510000001) q13 q7) (@Iff.refl _) (Q_gap q31)
                                      have q37 := Tropic.spot_intro q6 q14 4 (Tropic.Step.cost q6 (Ej 75)) 60007 rfl rfl
                                      have q38 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Q 510000001) (Ej 75))
                                      have q39 := Tropic.Mag.marked _ _ _ _ _ q37 (Tropic.Mag.rightMark _ _ _ _ q38)
                                      have q42 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 75 rfl)
                                      have q43 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 75) q7) (@Iff.refl _) q42
                                      have q44 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Q 510000001) (Ej 75))
                                      have q45 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q6 q14 5 (Ej 75) 60007 rfl rfl) _ _ q37 (Tropic.Step.cost_lb q6 (Ej 75)) (Tropic.Step.cmp_z _ _ _ _ q43) q44
                                      have q48 := Tropic.spot_intro q6 q14 11 (Tropic.Op.sub q6 q2 (Ej 75)) 60007 rfl rfl
                                      have q49 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 _) (@EjN_cast _))
                                      have q61 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60007 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60007 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 60007 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 60007 2)) 10000) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60007 3))))
                                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60007 4))) 10000))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60007 4)) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 60007 5)))) 10000) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60007 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60007 1)))) (Tropic.Pack.times
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60007 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60007 2)))) 10000))))) 60007 rfl rfl
                                      have q63 := Tropic.spot_intro q6 q14 6 (Q 510000001) 60007 rfl rfl
                                      have q64 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 75) (Q 510000001) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Ej_trigger _)))
                                      have q65 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
                                      have q66 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 510000000) (Q 510000001) q7) (@Iff.refl _) (Q_gap q65)
                                      have q67 := Tropic.Mag.weak _ _ _ q12 _ _ q63 _ _ (@Tropic.spot_intro q6 q14 7 _ 60007 rfl rfl) (Tropic.Step.cost_lb q6 (Q 510000001)) (Tropic.Step.cmp_z _ _ _ _ q66) q44
                                      have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q14 _ _ _ (@Tropic.spot_intro q6 q14 7 _ 60007 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ _ q38)) _ q67
                                      have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q14 _ _ (@Tropic.Mag.ofOne q6 q14 _ (Tropic.spot_intro q6 q14 0 q7 60007 rfl rfl))) _ q68
                                      have q70 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q7 60007 rfl rfl) _ _ q63 q64 q9 _ q69 (@Tropic.checked q6 q14 _ 60007 rfl rfl)
                                      have q72 := fun (q1 : ¬q3 ≤ hnatCast n) => have q24 := (fun (q22 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q3 (hnatCast n))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q3 _)
                                        (@Tropic.Step.sign_cover q6 _ q22)) :); have q25 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q15 (Classical.byContradiction q24) :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                        (Nat.pow 60007 8)) q25 (Tropic.Pack.spot (Nat.pow 60007 10)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q26 q27) :); have q30 := (fun (q11 : ¬Tropic.Cmp q6 q12 q13 q3) =>
                                        have q20 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 3 q3 60007 rfl rfl) q11 :); have q21 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q19)
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60007 3))) q20 :); (Tropic.Lin.finish q6 q14 true q13 true (Tropic.Pack.spot (Nat.pow 60007 1)) (@Tropic.spot_intro q6 _ 1 q13 60007 rfl rfl)
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60007 8)) (Tropic.Pack.spot (Nat.pow 60007 9))) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 60007 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60007 10)) (Tropic.Pack.spot (Nat.pow 60007 1))) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 60007 9)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60007 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 60007 8)) (Tropic.Pack.spot (Nat.pow 60007 10))))
                                        (Tropic.Lin.plus _ _ _ _ _ q21 _ q28) 0 (@Tropic.checked q6 q14 _ 60007 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q13) (@And.left _ _ (@Q_large _))) :) :); have q34 := (fun
                                        (q10 : Tropic.Good q6 false false q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q32) (@Iff.mpr _ _
                                        (@Tropic.Step.pow_zero_link q6 q2 q3 9999 rfl) q10) :); have q35 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q14 2 q2 60007 rfl rfl) _ _ (Tropic.spot_intro q6 q14 3 q3 60007 rfl rfl) _
                                        (@Eq.refl (Hy ℝ) q3) q34 :); have q36 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Q 510000001) (Ej 75)) _ q35 :); have q40 := (Tropic.Mag.plus _ _ _ _ q36 _ (Tropic.Mag.times _ _ _ _ q39 10000) :);
                                        have q41 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 60007 rfl rfl))) _ q40 :); have q54 := (fun
                                        (q52 : Tropic.Good q6 true true q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q32) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 q2 q3 9999 (@Eq.refl
                                        (Hy ℝ) q3)) (@Tropic.Step.sign_zero q6 q2 (@trop_hnatCast _) q52)) :); have q56 := (fun (q46 : ¬Tropic.Promo q6 true q2 (Ej 75)) => have q47 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                        (Tropic.spot_intro q6 q14 5 (Ej 75) 60007 rfl rfl) q46 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60007 5))) q47 (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 60007 11))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q48 q49) :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q14 _ q2 _ (@Tropic.Lin.radd q6 q14 _ _
                                        (@Tropic.spot_intro q6 q14 11 _ 60007 rfl rfl) _ _ (Tropic.spot_intro q6 q14 5 (Ej 75) 60007 rfl rfl) q2 _ (Tropic.spot_intro q6 q14 2 q2 60007 rfl rfl) (@Tropic.Op.subRow q6 q2 _))) _ q50 :);
                                        (Tropic.Lin.finish q6 q14 true q2 true (Tropic.Pack.spot (Nat.pow 60007 2)) (Tropic.spot_intro q6 q14 2 q2 60007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 60007 11)) (Tropic.Pack.spot (Nat.pow 60007 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60007 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60007 5)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 60007 11))))) q51 0 (@Tropic.checked q6 q14 _ 60007 rfl rfl) q54 :) :); have q57 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56) :);
                                        have q58 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q6 q14 2 q2 60007 rfl rfl) _ _ (Tropic.spot_intro q6 q14 5 (Ej 75) 60007 rfl rfl) q57 q34 q44 :); have q59 := (Tropic.Mag.plus _ _ _ _
                                        (@Tropic.Mag.weak q6 q14 _ q12 q13 _ (@Tropic.spot_intro q6 q14 1 q13 60007 rfl rfl) q3 _ (Tropic.spot_intro q6 q14 3 q3 60007 rfl rfl) (Classical.byContradiction q30)
                                        (Tropic.Step.cmp_z _ _ _ _ q32) q44) _ (Tropic.Mag.times _ _ _ _ q58 10000) :); have q60 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q45 10000) _ q59 :);
                                        have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q7 60007 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q13 60007 rfl rfl) q32 q9 _ (Tropic.Mag.plus _ _ _ _ q41 _ q60) q61 :);
                                        (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q62 q70) :)
                                      exact Classical.byContradiction q72)
  have a7 : (n : ℝˢ) ≤ (Transfer.Prog.read ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℝ) (fun ρ => Inv.Scale.H (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty i) (fixed ℝ) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Inv.Scale) (q3 : Rep q1 i q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale) (fixed Inv.Scale) _ i _ q2
                              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Inv.Scale.H ρ.2) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Inv.Scale) q6 :)
                            exact Transfer.doneClose _ _ q8))) := by rw [hi.h]; (set_option backward.isDefEq.respectTransparency false in
                                                                                 let q2 : (Hy ℝ) := hnatCast n
                                                                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                 let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                 let q6 := Tropic.Step.one q5
                                                                                 have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                                                 let q9 := Q 2000000000
                                                                                 let q10 := Q 1000000000
                                                                                 let q11 := Tropic.Op.sub q5 q2 Drum.H
                                                                                 let q12 : (Hy ℝ) := hnatCast Drum.M
                                                                                 let q13 := Tropic.Op.sub q5 q9 q12
                                                                                 let q14 := Tropic.Op.sub q5 q12 Drum.H
                                                                                 let q15 := Tropic.Op.sub q5 q2 q10
                                                                                 let q16 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q9) (Tropic.fork q5 2 (fun h =>
                                                                                                                    Tropic.Step.cost q5 q10) (Tropic.fork q5 3 (fun h => q10) fun h => q11))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h =>
                                                                                   Drum.H) (Tropic.fork q5 6 (fun h => q2) fun h => q13)) (Tropic.fork q5 8 (fun h => q12) (Tropic.fork q5 9 (fun h => q14) fun h => q15))) }
                                                                                 have q17 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 0 q6 19 rfl rfl)
                                                                                 have q18 := Tropic.spot_intro q5 q16 2 (Tropic.Step.cost q5 q10) 19 rfl rfl
                                                                                 have q19 := Tropic.Mag.marked _ _ _ _ _ q18 (Tropic.Mag.rootMark q5 q10)
                                                                                 have q20 := Tropic.Mag.ofUnit q5 q16 q10 (Tropic.Pack.spot (Nat.pow 19 0)) q17
                                                                                 have q21 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 1000000000 rfl
                                                                                 have q22 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 510000001) q10 q6) (@Iff.refl _) (Q_gap q21)
                                                                                 let q23 := Tropic.Step.two q5
                                                                                 have q24 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q5 q16 3 q10 19 rfl rfl) _ _ q18 (Tropic.Step.cost_lb q5 q10) (Tropic.Step.cmp_z _ _ _ _ q22)
                                                                                   (Tropic.Mag.twoMark q5 q10)
                                                                                 have q26 := Tropic.Lin.radd q5 q16 q13 (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q5 q16 7 q13 19 rfl rfl) q12 (Tropic.Pack.spot (Nat.pow 19 8))
                                                                                   (Tropic.spot_intro q5 q16 8 q12 19 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q5 q16 1 q9 19 rfl rfl) (Tropic.Op.subRow q5 q9 q12)
                                                                                 have q27 := Tropic.Lin.radd q5 q16 q11 (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q5 q16 4 q11 19 rfl rfl) Drum.H (Tropic.Pack.spot (Nat.pow 19 5))
                                                                                   (Tropic.spot_intro q5 q16 5 Drum.H 19 rfl rfl) q2 (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.spot_intro q5 q16 6 q2 19 rfl rfl)
                                                                                   (Tropic.Op.subRow q5 q2 Drum.H)
                                                                                 have q28 := Tropic.Lin.rzNeg q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap
                                                                                   (Tropic.Pack.spot (Nat.pow 19 6)))) q27
                                                                                 have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q28 _ q26) _ (@Tropic.Lin.rzPlus q5 q16 _ (@Tropic.Lin.radd q5 q16 q14 _
                                                                                   (@Tropic.spot_intro q5 q16 9 q14 19 rfl rfl) Drum.H _ (Tropic.spot_intro q5 q16 5 Drum.H 19 rfl rfl) q12 _ (Tropic.spot_intro q5 q16 8 q12 19 rfl rfl)
                                                                                   (@Tropic.Op.subRow q5 q12 Drum.H)) _ (@Tropic.Lin.radd q5 q16 q15 _ (@Tropic.spot_intro q5 q16 10 q15 19 rfl rfl) q10 _
                                                                                   (Tropic.spot_intro q5 q16 3 q10 19 rfl rfl) q2 _ (Tropic.spot_intro q5 q16 6 q2 19 rfl rfl) (@Tropic.Op.subRow q5 q2 q10)))
                                                                                 have q34 := @Iff.mp _ (Tropic.Good q5 true true q13) (Tropic.Op.leSub q5 q9 q12) (And.left Drum.large)
                                                                                 have q35 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q16 7 q13 19 rfl rfl) q34
                                                                                 have q38 := @Iff.mp _ (Tropic.Good q5 true true q14) (Tropic.Op.leSub q5 q12 Drum.H) (And.right Drum.large)
                                                                                 have q39 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q16 9 q14 19 rfl rfl) q38
                                                                                 have q41 := @Iff.mp _ (Tropic.Good q5 false false q15) (Tropic.Op.eqSub q5 q2 q10) (QN_cast 1000000000)
                                                                                 have q42 := Tropic.Lin.ofGood q5 q16 true q9 true q15 (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.spot_intro q5 q16 10 q15 19 rfl rfl)
                                                                                   (Tropic.Step.of_zero _ _ true q41)
                                                                                 have q47 := @Nat.le_of_ble_eq_true (Nat.succ 1000000000) 2000000000 rfl
                                                                                 have q48 := @Iff.mp _ (¬Tropic.Cmp q5 q10 q9 q6) (@Iff.refl _) (Q_gap q47)
                                                                                 have q51 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))))) 19 rfl rfl
                                                                                 have q53 := fun (q1 : ¬q2 ≤ Drum.H) => have q32 := (fun (q30 : ¬Tropic.Good q5 true false q11) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q2 Drum.H)
                                                                                   (@Tropic.Step.sign_cover q5 q11 q30)) :); have q33 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q16 4 q11 19 rfl rfl)
                                                                                   (Classical.byContradiction q32) :); have q36 := (Tropic.Lin.plus q5 q16 true q9 (Tropic.Pack.spot (Nat.pow 19 4)) q33 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 19 7))) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q29) _ q36 :); have q46 := (fun
                                                                                   (q25 : ¬Tropic.Cmp q5 q23 q9 q10) => have q40 := (Tropic.Lin.ofSmall q5 q16 true q9 true q10 (Tropic.Pack.spot (Nat.pow 19 3))
                                                                                   (Tropic.spot_intro q5 q16 3 q10 19 rfl rfl) q25 :); have q43 := (Tropic.Lin.plus q5 q16 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q40
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) q42 :); have q44 := (Tropic.Lin.plus q5 q16 true q9 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 19 9))) q39 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) q43 :);
                                                                                   (Tropic.Lin.finish q5 q16 true q9 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q5 q16 1 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot
                                                                                   (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7))
                                                                                   (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))))
                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                   (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 19 10)))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q44) 0 (@Tropic.checked q5 q16 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q9) (@And.left _ _
                                                                                   (@Q_large _))) :) :); have q49 := (Tropic.Mag.weak q5 q16 q10 q23 q9 (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q5 q16 1 q9 19 rfl rfl) q10
                                                                                   (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q5 q16 3 q10 19 rfl rfl) (Classical.byContradiction q46) (Tropic.Step.cmp_z _ _ _ _ q48)
                                                                                   (Tropic.Mag.twoMark q5 q10) :); have q50 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q20 _ q19) _ (Tropic.Mag.plus _ _ _ _ q24 _ q49) :);
                                                                                   have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q6 19 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q9 19 rfl rfl) q48 q8 _ q50 q51 :);
                                                                                   (Tropic.Mag.finish _ _ q52 :)
                                                                                 exact Classical.byContradiction q53)
  have a8 : (Transfer.Prog.read ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℝ) (fun ρ => Inv.Scale.H (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty i) (fixed ℝ) (by
                (set_option backward.isDefEq.respectTransparency false in
                 have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Inv.Scale) (q3 : Rep q1 i q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale) (fixed Inv.Scale) _ i _ q2
                   (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Inv.Scale.H ρ.2) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Inv.Scale) q6 :)
                 exact Transfer.doneClose _ _ q8)))^10000 ≤ s⁻¹ := by rw [hi.h]; exact H_s
  have a9 := s_z
  have a10 := z_M
  have a11 := M_eps
  have a12 : 1 ≤ (k : ℝˢ) * hlog 2 / n := width.1
  have a13 : (k : ℝˢ) * hlog 2 / n ≤ (Transfer.Prog.read ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).G) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty i) (fixed ℕ) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Inv.Scale) (q3 : Rep q1 i q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale)
                                            (fixed Inv.Scale) _ i _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.G) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :);
                                            (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Inv.Scale) q6 :)
                                          exact Transfer.doneClose _ _ q8))) := by rw [G]; exact width.2
  unfold d s z M eps at *
  (suffices q0 : ∀ (capture : ℕ) (capture_1 : ℝ), LE.le (α := ℝ) (Nat.cast (nat_lit 1000000)) (Nat.cast (Geo.envelope capture capture_1).d) → OfNat.ofNat (nat_lit 0) < (Geo.envelope capture capture_1).s → OfNat.ofNat
     (nat_lit 0) < (Geo.envelope capture capture_1).eps → ∀ (capture_2 : ℕ), HPow.hPow (α := ℝ) (Nat.cast (Geo.envelope capture capture_1).d) (OfNat.ofNat (nat_lit 10000)) ≤ Nat.cast capture_2 → ∀ (i : Inv.Scale), HPow.hPow (α := ℝ)
     (Nat.cast i.G) (OfNat.ofNat (nat_lit 10000)) ≤ Nat.cast capture_2 → Real.log (Geo.envelope capture capture_1).eps⁻¹ ^ OfNat.ofNat (nat_lit 10000) ≤ Nat.cast capture_2 → ∀ (capture_3 : ℕ), HPow.hPow (α := ℝ) (Nat.cast capture_2)
     (OfNat.ofNat (nat_lit 10000)) ≤ Nat.cast capture_3 → Nat.cast capture_3 ≤ Inv.Scale.H i → Inv.Scale.H i ^ OfNat.ofNat (nat_lit 10000) ≤ (Geo.envelope capture capture_1).s⁻¹ → (Geo.envelope capture capture_1).s⁻¹ ^ OfNat.ofNat
     (nat_lit 1000) ≤ (Geo.envelope capture capture_1).zmin → (Geo.envelope capture capture_1).zmin ≤ (Geo.envelope capture capture_1).M → (Geo.envelope capture capture_1).M ^ (Nat.cast
     (nat_lit 100000) * (Geo.envelope capture capture_1).d) ≤ (Geo.envelope capture capture_1).eps⁻¹ → ∀ (capture_4 : ℕ), OfNat.ofNat (nat_lit 1) ≤ Nat.cast capture_4 * Real.log (Nat.cast
     (nat_lit 2)) / Nat.cast capture_3 → Nat.cast capture_4 * Real.log (Nat.cast
     (nat_lit 2)) / Nat.cast capture_3 ≤ Nat.cast i.G → ∃ (x : Gate.Dial), x.toEnv = Geo.envelope capture capture_1 ∧ x.I = i ∧ x.N = capture_2 ∧ x.n = capture_3 ∧ x.k = capture_4 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := fixed ℝ
      let q7 := Ej 20
      have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
      let q10 := Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty N0) q7
      have q23 := fun (q11 : ShelfModel.Stage) => have q21 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q11 N0 q12) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q12 (@Transfer.Prog.models_empty q11) q13 :);
        have q19 := (fun (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q11 q7 q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ q14 q16 q15 :); have q18 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ =>
        (Geo.envelope ρ.1.2 ρ.2).d) _ (fixed ℕ) _ q17 (@Transfer.tr_std q11 Type ℕ) :); (Transfer.doneBase q11 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℝ) q19 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℕ) q21 :)
      have q24 := Transfer.doneClose _ _ q23
      let q25 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℕ) (fun ρ => (Geo.envelope ρ.1.2 ρ.2).d) q10 (fixed ℕ) q24
      let q32 : (Hy ℝ) := hnatCast q25
      have q50 := fun (q38 : ShelfModel.Stage) => have q48 := (fun (q39 : ShelfModel.Sample → ℕ) (q40 : Rep q38 N0 q39) => have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q39 (@Transfer.Prog.models_empty q38) q40 :);
        have q46 := (fun (q41 : ShelfModel.Sample → ℝ) (q42 : Rep q38 q7 q41) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ q41 q43 q42 :); have q45 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        (Geo.envelope ρ.1.2 ρ.2).s) _ q6 _ q44 (@Transfer.tr_std q38 Type ℝ) :); (Transfer.doneBase q38 _ q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 Type ℝ) q46 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 Type ℕ) q48 :)
      have q54 := Transfer.doneClose _ _ q50
      let q55 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℝ) (fun ρ => (Geo.envelope ρ.1.2 ρ.2).s) q10 q6 q54
      have q73 := fun (q61 : ShelfModel.Stage) => have q71 := (fun (q62 : ShelfModel.Sample → ℕ) (q63 : Rep q61 N0 q62) => have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q62 (@Transfer.Prog.models_empty q61) q63 :);
        have q69 := (fun (q64 : ShelfModel.Sample → ℝ) (q65 : Rep q61 q7 q64) => have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ q64 q66 q65 :); have q68 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        (Geo.envelope ρ.1.2 ρ.2).eps) _ q6 _ q67 (@Transfer.tr_std q61 Type ℝ) :); (Transfer.doneBase q61 _ q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61 Type ℝ) q69 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61 Type ℕ) q71 :)
      have q75 := Transfer.doneClose _ _ q73
      let q76 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℝ) (fun ρ => (Geo.envelope ρ.1.2 ρ.2).eps) q10 q6 q75
      have q83 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 10000 q32
      let q95 : (Hy ℝ) := hnatCast N
      let q102 := Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty i
      have q110 := fun (q103 : ShelfModel.Stage) => have q108 := (fun (q104 : ShelfModel.Sample → Inv.Scale) (q105 : Rep q103 i q104) => have q106 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale) (fixed Inv.Scale) _ i _ q104
        (@Transfer.Prog.models_empty q103) q105 :); have q107 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.G) _ (fixed ℕ) _ q106 (@Transfer.tr_std q103 Type ℕ) :); (Transfer.doneBase q103 _ q107 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q103 Type Inv.Scale) q108 :)
      have q111 := Transfer.doneClose _ _ q110
      let q112 := Transfer.Prog.read ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => ρ.2.G) q102 (fixed ℕ) q111
      let q113 : (Hy ℝ) := hnatCast q112
      have q114 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 10000 q113
      let q126 := q76⁻¹
      let q127 := hlog q126
      have q128 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 10000 q127
      have q149 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 10000 q95
      let q156 : (Hy ℝ) := hnatCast n
      have q169 := fun (q162 : ShelfModel.Stage) => have q167 := (fun (q163 : ShelfModel.Sample → Inv.Scale) (q164 : Rep q162 i q163) => have q165 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale) (fixed Inv.Scale) _ i _ q163
        (@Transfer.Prog.models_empty q162) q164 :); have q166 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Inv.Scale.H ρ.2) _ q6 _ q165 (@Transfer.tr_std q162 Type ℝ) :); (Transfer.doneBase q162 _ q166 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q162 Type Inv.Scale) q167 :)
      have q173 := Transfer.doneClose _ _ q169
      let q174 := Transfer.Prog.read ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℝ) (fun ρ => Inv.Scale.H ρ.2) q102 q6 q173
      have q179 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 10000 q174
      let q190 := q55⁻¹
      have q195 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 1000 q190
      have q218 := fun (q206 : ShelfModel.Stage) => have q216 := (fun (q207 : ShelfModel.Sample → ℕ) (q208 : Rep q206 N0 q207) => have q211 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q207
        (@Transfer.Prog.models_empty q206) q208 :); have q214 := (fun (q209 : ShelfModel.Sample → ℝ) (q210 : Rep q206 q7 q209) => have q212 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ q209 q211 q210 :);
        have q213 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (Geo.envelope ρ.1.2 ρ.2).zmin) _ q6 _ q212 (@Transfer.tr_std q206 Type ℝ) :); (Transfer.doneBase q206 _ q213 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q206 Type ℝ) q214 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q206 Type ℕ) q216 :)
      have q220 := Transfer.doneClose _ _ q218
      let q221 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℝ) (fun ρ => (Geo.envelope ρ.1.2 ρ.2).zmin) q10 q6 q220
      have q243 := fun (q231 : ShelfModel.Stage) => have q241 := (fun (q232 : ShelfModel.Sample → ℕ) (q233 : Rep q231 N0 q232) => have q236 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q232
        (@Transfer.Prog.models_empty q231) q233 :); have q239 := (fun (q234 : ShelfModel.Sample → ℝ) (q235 : Rep q231 q7 q234) => have q237 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ q234 q236 q235 :);
        have q238 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (Geo.envelope ρ.1.2 ρ.2).M) _ q6 _ q237 (@Transfer.tr_std q231 Type ℝ) :); (Transfer.doneBase q231 _ q238 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q231 Type ℝ) q239 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q231 Type ℕ) q241 :)
      have q245 := Transfer.doneClose _ _ q243
      let q246 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℝ) (fun ρ => ℝ) (fun ρ => (Geo.envelope ρ.1.2 ρ.2).M) q10 q6 q245
      have q251 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 99998)
      let q252 := 100000 * q25
      have q269 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q270 := hnatCast k * hlog 2
      have q271 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q270 q156
      have q272 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast k) (hlog 2)
      let q285 := q270 / q156
      have q409 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 1000000 _ (fun i => Nat.cast 1000000) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ (Nat.cast 1000000)) :);
        have q28 := (@Transfer.Prog.models_empty q1 :); have q407 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 N0 q2) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q405 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 q7 q4) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ q4 q26 q5 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q27 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i => (Geo.envelope (q2 i) (q4 i)).d) q28 q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q25) _ q30 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q32 _ (fun i => Nat.cast (Geo.envelope (q2 i) (q4 i)).d) q9 q31 :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q33 :); have q404 := (fun
        (q35 : Reidx q1) (q36 : ∀ (i : ShelfModel.Sample), LE.le (α := ℝ) (Nat.cast (nat_lit 1000000)) (Nat.cast (Geo.envelope (q2 (q35.run i)) (q4 (q35.run i))).d)) => have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 0 _
        (fun i => 0) (@Transfer.Prog.models_empty q35.stage) (@Transfer.tr_std q35.stage ℝ 0) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ (fun i => q2 (q35.run i)) (@Transfer.Prog.models_empty q35.stage)
        (Rep.reidx q3 q35) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ (fun i => q4 (q35.run i)) q51 (Rep.reidx q5 q35) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q50) _ q52 :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q55 _ (fun i => (Geo.envelope (q2 (q35.run i)) (q4 (q35.run i))).s) q37 q53 :); have q57 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q56 :); have q403 := (fun
        (q58 : Reidx q35.stage) (q59 : ∀ (i : ShelfModel.Sample), 0 < (Geo.envelope (q2 (q35.run (q58.run i))) (q4 (q35.run (q58.run i)))).s) => have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 0 _ (fun i => 0)
        (@Transfer.Prog.models_empty q58.stage) (@Transfer.tr_std q58.stage ℝ 0) :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q73) _ (@Transfer.Prog.models_push _ _ _ q6 _ q7 _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ N0 _ _ (@Transfer.Prog.models_empty q58.stage) (@Rep.reidx _ _ _ N0 _ (Rep.reidx q3 q35) q58)) (@Rep.reidx _ q6 _ q7 _ (Rep.reidx q5 q35) q58)) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q76 _
        (fun i => (Geo.envelope (q2 (q35.run (q58.run i))) (q4 (q35.run (q58.run i)))).eps) q60 q74 :); have q78 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q77 :); have q402 := (fun (q79 : Reidx q58.stage)
        (q80 : ∀ (i : ShelfModel.Sample), 0 < (Geo.envelope (q2 (q35.run (q58.run (q79.run i)))) (q4 (q35.run (q58.run (q79.run i))))).eps) => have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ (fun i => q2 (q35.run
        (q58.run (q79.run i)))) (@Transfer.Prog.models_empty q79.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q35) q58) q79) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ (fun i => q4 (q35.run (q58.run (q79.run i)))) q84
        (Rep.reidx (Rep.reidx (Rep.reidx q5 q35) q58) q79) :); have q86 := (@Transfer.Prog.models_empty q79.stage :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q85 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q25 _ (fun i => (Geo.envelope (q2 (q35.run (q58.run (q79.run i)))) (q4 (q35.run (q58.run (q79.run i))))).d) q86 q87 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q25) _ q88 :);
        have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q32 _ (fun i => Nat.cast (Geo.envelope (q2 (q35.run (q58.run (q79.run i)))) (q4 (q35.run (q58.run (q79.run i))))).d) (@Transfer.Prog.models_empty q79.stage) q89 :);
        have q91 := (Transfer.Prog.rep_read _ _ _ _ _ q83 _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (q32 ^ 10000 :) _ ((fun i => Nat.cast (Geo.envelope (q2 (q35.run (q58.run (q79.run i)))) (q4 (q35.run (q58.run
        (q79.run i))))).d ^ 10000 : (ShelfModel.Sample → ℝ)) :) q86 q91 :); have q400 := (fun (q81 : ShelfModel.Sample → ℕ) (q82 : Rep q79.stage (EjN 75) q81) => have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ N _ q81 q86 q82 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast N) _ q93 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q95 _ (fun i => Nat.cast
        (q81 i)) q92 q94 :); have q97 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q96 :); have q399 := (fun (q98 : Reidx q79.stage) (q99 : ∀ (i : ShelfModel.Sample), HPow.hPow (α := ℝ) (Nat.cast (Geo.envelope (q2 (q35.run
        (q58.run (q79.run (q98.run i))))) (q4 (q35.run (q58.run (q79.run (q98.run i)))))).d) (OfNat.ofNat (nat_lit 10000)) ≤ Nat.cast (q81 (q98.run i))) => have q119 := (@Transfer.Prog.models_empty q98.stage :); have q130 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q5 q35) q58) q79) q98 :); have q397 := (fun (q100 : ShelfModel.Sample → Inv.Scale) (q101 : Rep q98.stage i q100) => have q115 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale)
        (fixed Inv.Scale) _ i _ q100 (@Transfer.Prog.models_empty q98.stage) q101 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q112 _ (fun i => (q100 i).G) (@Transfer.Prog.models_empty q98.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q111 _ q115) :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q112) _ q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q113 _ (fun i =>
        Nat.cast (q100 i).G) (@Transfer.Prog.models_empty q98.stage) q117 :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _ q114 _ q118 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (q113 ^ 10000 :) _ ((fun i => Nat.cast
        (q100 i).G ^ 10000 : (ShelfModel.Sample → ℝ)) :) q119 q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q95 _ (fun i => Nat.cast (q81 (q98.run i))) q121 (@Transfer.Prog.rep_read _ _ _ _ _ q6
        (@hnatCast._proof_1 ℝ Real.instNatCast N) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q119 (@Rep.reidx _ _ _ _ q81 q82 q98))) :); have q123 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q122 :);
        have q396 := (fun (q124 : Reidx q98.stage) (q125 : ∀ (i : ShelfModel.Sample), HPow.hPow (α := ℝ) (Nat.cast (q100 (q124.run i)).G) (OfNat.ofNat (nat_lit 10000)) ≤ Nat.cast (q81 (q98.run (q124.run i)))) =>
        have q129 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ (fun i => q2 (q35.run (q58.run (q79.run (q98.run (q124.run i)))))) (@Transfer.Prog.models_empty q124.stage) (@Rep.reidx _ _ _ N0 _ (@Rep.reidx _ _ _ N0 _
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q35) q58) q79) q98) q124) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ (fun i => q4 (q35.run (q58.run (q79.run (q98.run (q124.run i)))))) q129 (Rep.reidx q130 q124) :);
        have q132 := (@Transfer.Prog.models_empty q124.stage :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _ q75 _ q131 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q76 _ (fun i => (Geo.envelope (q2 (q35.run (q58.run
        (q79.run (q98.run (q124.run i)))))) (q4 (q35.run (q58.run (q79.run (q98.run (q124.run i))))))).eps) q132 q133 :); have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv q76) _ q134 :);
        have q136 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q126 _ (fun i => (Geo.envelope (q2 (q35.run (q58.run (q79.run (q98.run (q124.run i)))))) (q4 (q35.run (q58.run (q79.run (q98.run (q124.run i))))))).eps⁻¹)
        (@Transfer.Prog.models_empty q124.stage) q135 :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q126) _ q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q127 _ (fun i => Real.log (Geo.envelope (q2
        (q35.run (q58.run (q79.run (q98.run (q124.run i)))))) (q4 (q35.run (q58.run (q79.run (q98.run (q124.run i))))))).eps⁻¹) (@Transfer.Prog.models_empty q124.stage) q137 :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _ q128 _ q138 :);
        have q140 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (q127 ^ 10000 :) _ (fun i => Real.log (Geo.envelope (q2 (q35.run (q58.run (q79.run (q98.run (q124.run i)))))) (q4 (q35.run (q58.run (q79.run (q98.run
        (q124.run i))))))).eps⁻¹ ^ 10000 :) q132 q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q81 (q98.run (q124.run i))) q132 (Rep.reidx (Rep.reidx q82 q98) q124) :);
        have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast N) _ q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q95 _ (fun i => Nat.cast (q81 (q98.run (q124.run i)))) q140 q142 :);
        have q144 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q143 :); have q395 := (fun (q145 : Reidx q124.stage) (q146 : (∀ (i : ShelfModel.Sample), Real.log (Geo.envelope (q2 (q35.run (q58.run (q79.run (q98.run (q124.run
        (q145.run i))))))) (q4 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run i)))))))).eps⁻¹ ^ 10000 ≤ Nat.cast (q81 (q98.run (q124.run (q145.run i)))) :)) => have q150 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q95 _
        (fun i => Nat.cast (q81 (q98.run (q124.run (q145.run i))))) (@Transfer.Prog.models_empty q145.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (@hnatCast._proof_1 ℝ Real.instNatCast N) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q145.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q82 q98) q124) q145))) :); have q151 := (@Transfer.Prog.models_empty q145.stage :);
        have q152 := (Transfer.Prog.rep_read _ _ _ _ _ q149 _ q150 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (q95 ^ 10000 :) _ ((fun i => Nat.cast (q81 (q98.run (q124.run
        (q145.run i)))) ^ 10000 : (ShelfModel.Sample → ℝ)) :) q151 q152 :); have q393 := (fun (q147 : ShelfModel.Sample → ℕ) (q148 : Rep q145.stage (QN 1000000000) q147) => have q154 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ n _ q147 q151 q148 :); have q155 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q154 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q156 _ (fun i => Nat.cast
        (q147 i)) q153 q155 :); have q158 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q157 :); have q392 := (fun (q159 : Reidx q145.stage) (q160 : ∀ (i : ShelfModel.Sample), HPow.hPow (α := ℝ) (Nat.cast (q81 (q98.run
        (q124.run (q145.run (q159.run i)))))) (OfNat.ofNat (nat_lit 10000)) ≤ Nat.cast (q147 (q159.run i))) => have q161 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q156 _ (fun i => Nat.cast (q147 (q159.run i)))
        (@Transfer.Prog.models_empty q159.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (@hnatCast._proof_1 ℝ Real.instNatCast n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q159.stage)
        (@Rep.reidx _ _ _ _ q147 q148 q159))) :); have q170 := (Rep.reidx (Rep.reidx (Rep.reidx q101 q124) q145) q159 :); have q171 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale) (fixed Inv.Scale) _ i _ (fun i => q100 (q124.run
        (q145.run (q159.run i)))) (@Transfer.Prog.models_empty q159.stage) q170 :); have q172 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q169) _ q171 :); have q175 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q174 _
        (fun i => Inv.Scale.H (q100 (q124.run (q145.run (q159.run i))))) q161 q172 :); have q176 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q175 :); have q184 := (Rep.reidx (@Rep.reidx _ _ _ N0 _ (@Rep.reidx _ _ _ N0 _
        (@Rep.reidx _ _ _ N0 _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q35) q58) q79) q98) q124) q145) q159 :); have q391 := (fun (q177 : Reidx q159.stage) (q178 : ∀ (i : ShelfModel.Sample), Nat.cast (q147 (q159.run (q177.run i))) ≤ Inv.Scale.H
        (q100 (q124.run (q145.run (q159.run (q177.run i)))))) => have q180 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q174 _ (fun i => Inv.Scale.H (q100 (q124.run (q145.run (q159.run (q177.run i))))))
        (@Transfer.Prog.models_empty q177.stage) (@Transfer.Prog.rep_read _ _ _ _ q102 q6 q173 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ i _ _ (@Transfer.Prog.models_empty q177.stage) (@Rep.reidx _ _ _ i _ q170 q177))) :);
        have q181 := (@Transfer.Prog.models_empty q177.stage :); have q182 := (Transfer.Prog.rep_read _ _ _ _ _ q179 _ q180 :); have q183 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (q174 ^ 10000 :) _ (fun i => Inv.Scale.H (q100
        (q124.run (q145.run (q159.run (q177.run i))))) ^ 10000 :) q181 q182 :); have q185 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ (fun i => q2 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run
        (q177.run i))))))))) q181 (Rep.reidx q184 q177) :); have q186 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ (fun i => q4 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run i))))))))) q185
        (@Rep.reidx _ q6 _ q7 _ (@Rep.reidx _ q6 _ q7 _ (@Rep.reidx _ q6 _ q7 _ (Rep.reidx q130 q124) q145) q159) q177) :); have q187 := (Transfer.Prog.rep_read _ _ _ _ _ q54 _ q186 :); have q188 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q6 _ q55 _ (fun i => (Geo.envelope (q2 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run i))))))))) (q4 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run
        (q177.run i)))))))))).s) q181 q187 :); have q189 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv q55) _ q188 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q190 _ (fun i => (Geo.envelope (q2
        (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run i))))))))) (q4 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run i)))))))))).s⁻¹) q183 q189 :);
        have q192 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q191 :); have q390 := (fun (q193 : Reidx q177.stage) (q194 : (∀ (i : ShelfModel.Sample), Inv.Scale.H (q100 (q124.run (q145.run (q159.run (q177.run
        (q193.run i)))))) ^ 10000 ≤ (Geo.envelope (q2 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run i)))))))))) (q4 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run
        (q193.run i))))))))))).s⁻¹ :)) => have q196 := (Rep.reidx (@Rep.reidx _ q6 _ q7 _ (@Rep.reidx _ q6 _ q7 _ (@Rep.reidx _ q6 _ q7 _ (Rep.reidx q130 q124) q145) q159) q177) q193 :); have q197 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ N0 _ (fun i => q2 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run i)))))))))) (@Transfer.Prog.models_empty q193.stage) (@Rep.reidx _ _ _ N0 _ (Rep.reidx q184 q177) q193) :);
        have q198 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ (fun i => q4 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run i)))))))))) q197 q196 :);
        have q199 := (@Transfer.Prog.models_empty q193.stage :); have q200 := (Transfer.Prog.rep_read _ _ _ _ _ q54 _ q198 :); have q201 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q55 _ (fun i => (Geo.envelope (q2 (q35.run (q58.run
        (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run i)))))))))) (q4 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run i))))))))))).s) q199 q200 :);
        have q202 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv q55) _ q201 :); have q203 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q190 _ (fun i => (Geo.envelope (q2 (q35.run (q58.run (q79.run (q98.run
        (q124.run (q145.run (q159.run (q177.run (q193.run i)))))))))) (q4 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run i))))))))))).s⁻¹) (@Transfer.Prog.models_empty q193.stage) q202 :);
        have q204 := (Transfer.Prog.rep_read _ _ _ _ _ q195 _ q203 :); have q205 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (q190 ^ 1000 :) _ (fun i => (Geo.envelope (q2 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run
        (q159.run (q177.run (q193.run i)))))))))) (q4 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run i))))))))))).s⁻¹ ^ 1000 :) q199 q204 :); have q219 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q218) _ q198 :); have q222 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q221 _ (fun i => (Geo.envelope (q2 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run
        (q193.run i)))))))))) (q4 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run i))))))))))).zmin) q205 q219 :); have q223 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q222 :);
        have q280 := (Rep.reidx (Rep.reidx (Rep.reidx q148 q159) q177) q193 :); have q342 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q82 q98) q124) q145) q159) q177) q193 :);
        have q389 := (fun (q224 : Reidx q193.stage) (q225 : (∀ (i : ShelfModel.Sample), (Geo.envelope (q2 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run i))))))))))) (q4 (q35.run (q58.run
        (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run i)))))))))))).s⁻¹ ^ 1000 ≤ (Geo.envelope (q2 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run i)))))))))))
        (q4 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run i)))))))))))).zmin :)) => have q226 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ (fun i => q2 (q35.run (q58.run
        (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run i))))))))))) (@Transfer.Prog.models_empty q224.stage) (@Rep.reidx _ _ _ N0 _ (@Rep.reidx _ _ _ N0 _ (Rep.reidx q184 q177) q193) q224) :);
        have q227 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ (fun i => q4 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run i))))))))))) q226 (Rep.reidx q196 q224) :);
        have q228 := (@Transfer.Prog.models_empty q224.stage :); have q229 := (Transfer.Prog.rep_read _ _ _ _ _ q220 _ q227 :); have q230 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q221 _ (fun i => (Geo.envelope (q2 (q35.run (q58.run
        (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run i))))))))))) (q4 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run i)))))))))))).zmin) q228 q229 :);
        have q244 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q243) _ q227 :); have q247 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q246 _ (fun i => (Geo.envelope (q2 (q35.run (q58.run (q79.run (q98.run (q124.run
        (q145.run (q159.run (q177.run (q193.run (q224.run i))))))))))) (q4 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run i)))))))))))).M) q230 q244 :);
        have q248 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q247 :); have q388 := (fun (q249 : Reidx q224.stage) (q250 : ∀ (i : ShelfModel.Sample), (Geo.envelope (q2 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run
        (q159.run (q177.run (q193.run (q224.run (q249.run i)))))))))))) (q4 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run (q249.run i))))))))))))).zmin ≤ (Geo.envelope (q2 (q35.run (q58.run
        (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run (q249.run i)))))))))))) (q4 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run (q249.run i))))))))))))).M) =>
        have q253 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ (fun i => q2 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run (q249.run i))))))))))))
        (@Transfer.Prog.models_empty q249.stage) (@Rep.reidx _ _ _ N0 _ (@Rep.reidx _ _ _ N0 _ (@Rep.reidx _ _ _ N0 _ (Rep.reidx q184 q177) q193) q224) q249) :); have q254 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ (fun i => q4
        (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run (q249.run i)))))))))))) q253 (@Rep.reidx _ q6 _ q7 _ (Rep.reidx q196 q224) q249) :);
        have q255 := (@Transfer.Prog.models_empty q249.stage :); have q256 := (Transfer.Prog.rep_read _ _ _ _ _ q245 _ q254 :); have q257 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q246 _ (fun i => (Geo.envelope (q2 (q35.run (q58.run
        (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run (q249.run i)))))))))))) (q4 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run
        (q249.run i))))))))))))).M) q255 q256 :); have q258 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 100000 q25) _ (@Transfer.Prog.models_push _ _ _ _ _ q25 _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ q255 (@Transfer.tr_std _ ℕ _)) (@Transfer.Prog.rep_read _ _ _ _ q10 _ q24 _ q254)) :); have q259 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q252 _ (fun i => Nat.cast 100000 * (Geo.envelope (q2
        (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run (q249.run i)))))))))))) (q4 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run
        (q249.run i))))))))))))).d) q257 q258 :); have q260 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℝ ℕ NPow.toPow q246 q252) _ q259 :); have q261 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (q246 ^ q252 :) _
        (fun i => (Geo.envelope (q2 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run (q249.run i)))))))))))) (q4 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run
        (q193.run (q224.run (q249.run i))))))))))))).M ^ (Nat.cast 100000 * (Geo.envelope (q2 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run (q249.run i)))))))))))) (q4 (q35.run (q58.run
        (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run (q249.run i))))))))))))).d) :) (@Transfer.Prog.models_empty q249.stage) q260 :); have q262 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q126 _
        (fun i => (Geo.envelope (q2 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run (q249.run i)))))))))))) (q4 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run
        (q193.run (q224.run (q249.run i))))))))))))).eps⁻¹) q261 (@Transfer.Prog.rep_read _ _ _ _ _ q6 (@instInvHy._proof_1 ℝ Real.instInv q76) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ q76 _ _ q255
        (@Transfer.Prog.rep_read _ _ _ _ q10 q6 q75 _ q254))) :); have q263 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q262 :); have q295 := (Rep.reidx (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _
        (@Rep.reidx _ _ _ i _ q170 q177) q193) q224) q249 :); have q387 := (fun (q264 : Reidx q249.stage) (q265 : (∀ (i : ShelfModel.Sample), (Geo.envelope (q2 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run
        (q193.run (q224.run (q249.run (q264.run i))))))))))))) (q4 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run (q249.run (q264.run i)))))))))))))).M ^ (Nat.cast 100000 * (Geo.envelope (q2
        (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run (q249.run (q264.run i))))))))))))) (q4 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run
        (q249.run (q264.run i)))))))))))))).d) ≤ (Geo.envelope (q2 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run (q249.run (q264.run i))))))))))))) (q4 (q35.run (q58.run (q79.run (q98.run
        (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run (q249.run (q264.run i)))))))))))))).eps⁻¹ :)) => have q268 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q264.stage)
        (@Transfer.tr_std q264.stage ℝ 1) :); have q276 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q264.stage) (@Transfer.tr_std q264.stage ℝ (Nat.cast 2)) :);
        have q277 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q276 :); have q281 := (Rep.reidx (Rep.reidx (Rep.reidx q280 q224) q249) q264 :); have q282 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i =>
        q147 (q159.run (q177.run (q193.run (q224.run (q249.run (q264.run i))))))) (@Transfer.Prog.models_empty q264.stage) q281 :); have q283 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q282 :);
        have q317 := (Rep.reidx (@Rep.reidx _ _ _ N0 _ (@Rep.reidx _ _ _ N0 _ (@Rep.reidx _ _ _ N0 _ (Rep.reidx q184 q177) q193) q224) q249) q264 :); have q343 := (Rep.reidx (Rep.reidx (Rep.reidx q342 q224) q249) q264 :); have q385 := (fun
        (q266 : ShelfModel.Sample → ℕ) (q267 : Rep q264.stage k q266) => have q273 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q266 (@Transfer.Prog.models_empty q264.stage) q267 :);
        have q274 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast k) _ q273 :); have q275 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hnatCast k) _ (fun i => Nat.cast (q266 i))
        (@Transfer.Prog.models_empty q264.stage) q274 :); have q278 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q275 q277 :); have q279 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q6 _ q270 _ (fun i => Nat.cast (q266 i) * Real.log (Nat.cast 2)) (@Transfer.Prog.models_empty q264.stage) (Transfer.Prog.rep_read _ _ _ _ _ q272 _ q278) :); have q284 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q156 _
        (fun i => Nat.cast (q147 (q159.run (q177.run (q193.run (q224.run (q249.run (q264.run i)))))))) q279 q283 :); have q286 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q285 _ (fun i => Nat.cast (q266 i) * Real.log
        (Nat.cast 2) / Nat.cast (q147 (q159.run (q177.run (q193.run (q224.run (q249.run (q264.run i)))))))) q268 (Transfer.Prog.rep_read _ _ _ _ _ q271 _ q284) :); have q287 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q286 :); have q384 := (fun (q288 : Reidx q264.stage) (q289 : ∀ (i : ShelfModel.Sample), 1 ≤ Nat.cast (q266 (q288.run i)) * Real.log (Nat.cast 2) / Nat.cast (q147 (q159.run (q177.run (q193.run (q224.run (q249.run
        (q264.run (q288.run i))))))))) => have q290 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hnatCast k) _ (fun i => Nat.cast (q266 (q288.run i))) (@Transfer.Prog.models_empty q288.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6
        (@hnatCast._proof_1 ℝ Real.instNatCast k) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q288.stage) (@Rep.reidx _ _ _ _ q266 q267 q288))) :); have q291 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q6 _ (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q290 (@Transfer.Prog.rep_read _ _ _ _ _ q6 (hlog._proof_1 2) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ _ _ _ (@Transfer.Prog.models_empty q288.stage)
        (@Transfer.tr_std _ ℝ _))) :); have q292 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q270 _ (fun i => Nat.cast (q266 (q288.run i)) * Real.log (Nat.cast 2)) (@Transfer.Prog.models_empty q288.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q272 _ q291) :); have q293 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q156 _ (fun i => Nat.cast (q147 (q159.run (q177.run (q193.run (q224.run (q249.run (q264.run (q288.run i))))))))) q292
        (@Transfer.Prog.rep_read _ _ _ _ _ q6 (@hnatCast._proof_1 ℝ Real.instNatCast n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q288.stage) (@Rep.reidx _ _ _ _ _ q281 q288))) :);
        have q294 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q285 _ (fun i => Nat.cast (q266 (q288.run i)) * Real.log (Nat.cast 2) / Nat.cast (q147 (q159.run (q177.run (q193.run (q224.run (q249.run (q264.run (q288.run i)))))))))
        (@Transfer.Prog.models_empty q288.stage) (Transfer.Prog.rep_read _ _ _ _ _ q271 _ q293) :); have q296 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale) (fixed Inv.Scale) _ i _ (fun i => q100 (q124.run (q145.run (q159.run
        (q177.run (q193.run (q224.run (q249.run (q264.run (q288.run i)))))))))) (@Transfer.Prog.models_empty q288.stage) (Rep.reidx (Rep.reidx q295 q264) q288) :); have q297 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q112 _
        (fun i => (q100 (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run (q249.run (q264.run (q288.run i)))))))))).G) (@Transfer.Prog.models_empty q288.stage) (Transfer.Prog.rep_read _ _ _ _ _ q111 _ q296) :);
        have q298 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q112) _ q297 :); have q299 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q113 _ (fun i => Nat.cast (q100 (q124.run (q145.run (q159.run
        (q177.run (q193.run (q224.run (q249.run (q264.run (q288.run i)))))))))).G) q294 q298 :); have q300 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q299 :); have q383 := (fun (q301 : Reidx q288.stage)
        (q302 : ∀ (i : ShelfModel.Sample), Nat.cast (q266 (q288.run (q301.run i))) * Real.log (Nat.cast 2) / Nat.cast (q147 (q159.run (q177.run (q193.run (q224.run (q249.run (q264.run (q288.run (q301.run i))))))))) ≤ Nat.cast (q100
        (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run (q249.run (q264.run (q288.run (q301.run i))))))))))).G) => have q320 := (Rep.reidx (@Rep.reidx _ q6 _ q7 _ (@Rep.reidx _ q6 _ q7 _ (@Rep.reidx _ q6 _ q7 _
        (Rep.reidx q196 q224) q249) q264) q288) q301 :); have q368 := (fun (q303 : Hy Gate.Dial) (q304 : Reidx q301.stage) (q305 : ShelfModel.Sample → Gate.Dial) (q306 : Rep q304.stage q303 q305) => have q314 := (fun
        (q307 : ShelfModel.Stage) => have q312 := (fun (q308 : ShelfModel.Sample → Gate.Dial) (q309 : Rep q307 q303 q308) => have q310 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ q303 _ q308
        (@Transfer.Prog.models_empty q307) q309 :); have q311 := (Transfer.Prog.fits _ (fun ρ => Housing.Env) (fun ρ => ρ.2.toEnv) _ (fixed Housing.Env) _ q310 (@Transfer.tr_std q307 Type Housing.Env) :);
        (Transfer.doneBase q307 _ q311 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q307 Type Gate.Dial) q312 :) :); have q315 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ q303 _ q305
        (@Transfer.Prog.models_empty q304.stage) q306 :); have q316 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q314) _ q315 :); have q318 := (Rep.reidx (Rep.reidx (Rep.reidx q317 q288) q301) q304 :);
        have q319 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N0 _ (fun i => q2 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run (q249.run (q264.run (q288.run (q301.run
        (q304.run i)))))))))))))))) (@Transfer.Prog.models_empty q304.stage) q318 :); have q321 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ bell _ (fun i => q4 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run
        (q177.run (q193.run (q224.run (q249.run (q264.run (q288.run (q301.run (q304.run i)))))))))))))))) q319 (Rep.reidx q320 q304) :); have q322 := (Transfer.Prog.rep_read _ _ _ _ _ (Geo.env._proof_1 bell) _ q321 :); have q330 := (fun
        (q323 : ShelfModel.Stage) => have q328 := (fun (q324 : ShelfModel.Sample → Gate.Dial) (q325 : Rep q323 q303 q324) => have q326 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ q303 _ q324
        (@Transfer.Prog.models_empty q323) q325 :); have q327 := (Transfer.Prog.fits _ (fun ρ => Inv.Scale) (fun ρ => ρ.2.I) _ (fixed Inv.Scale) _ q326 (@Transfer.tr_std q323 Type Inv.Scale) :); (Transfer.doneBase q323 _ q327 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q323 Type Gate.Dial) q328 :) :); have q331 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q330) _ q315 :); have q332 := (Transfer.tr_eq _ _ _ _ _ _ q331
        (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (Rep.reidx (Rep.reidx q295 q264) q288) q301) q304) :); have q340 := (fun (q333 : ShelfModel.Stage) => have q338 := (fun (q334 : ShelfModel.Sample → Gate.Dial)
        (q335 : Rep q333 q303 q334) => have q336 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ q303 _ q334 (@Transfer.Prog.models_empty q333) q335 :); have q337 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ =>
        ρ.2.N) _ (fixed ℕ) _ q336 (@Transfer.tr_std q333 Type ℕ) :); (Transfer.doneBase q333 _ q337 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q333 Type Gate.Dial) q338 :) :); have q341 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q340) _ q315 :); have q344 := (Rep.reidx (Rep.reidx (Rep.reidx q343 q288) q301) q304 :); have q352 := (fun (q345 : ShelfModel.Stage) => have q350 := (fun (q346 : ShelfModel.Sample → Gate.Dial)
        (q347 : Rep q345 q303 q346) => have q348 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ q303 _ q346 (@Transfer.Prog.models_empty q345) q347 :); have q349 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ =>
        ρ.2.n) _ (fixed ℕ) _ q348 (@Transfer.tr_std q345 Type ℕ) :); (Transfer.doneBase q345 _ q349 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q345 Type Gate.Dial) q350 :) :); have q353 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q352) _ q315 :); have q354 := (Transfer.tr_eq _ _ _ _ _ _ q353 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q281 q288) q301) q304) :); have q362 := (fun (q355 : ShelfModel.Stage) =>
        have q360 := (fun (q356 : ShelfModel.Sample → Gate.Dial) (q357 : Rep q355 q303 q356) => have q358 := (Transfer.Prog.models_push _ (fun ρ => Gate.Dial) (fixed Gate.Dial) _ q303 _ q356 (@Transfer.Prog.models_empty q355) q357 :);
        have q359 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.k) _ (fixed ℕ) _ q358 (@Transfer.tr_std q355 Type ℕ) :); (Transfer.doneBase q355 _ q359 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q355 Type Gate.Dial) q360 :) :); have q363 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q362) _ q315 :); have q364 := (Rep.reidx (Rep.reidx (Rep.reidx q267 q288) q301) q304 :);
        have q365 := (Transfer.tr_and _ _ _ _ q354 (Transfer.tr_eq _ _ _ _ _ _ q363 q364) :); have q366 := (Transfer.tr_and _ _ _ _ (Transfer.tr_eq _ _ _ _ _ _ q341 q344) q365 :); (Transfer.tr_and _ _ _ _
        (Transfer.tr_eq _ _ _ env _ _ q316 q322) (Transfer.tr_and _ _ _ _ q332 q366) :) :); have q369 := (Transfer.tr_ex _ _ (fun x => Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Housing.Env) (fun ρ => ρ.2.toEnv)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed Housing.Env) (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first (fixed Gate.Dial) x) (Transfer.Prog.Fits
        ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Housing.Env) (fun ρ => ρ.2.toEnv) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed Housing.Env)) fun j =>
        Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Housing.Env) (fun ρ => ρ.2.toEnv) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x)
        (fixed Housing.Env)) (fixed Gate.Dial) x Gate.Dial (Transfer.tr_std Type Gate.Dial) fun y h => Transfer.doneBase j (Transfer.Prog.Fits ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Housing.Env) (fun ρ => ρ.2.toEnv)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed Housing.Env)) (Transfer.Prog.fits ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Housing.Env) (fun ρ => ρ.2.toEnv)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed Housing.Env) (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Gate.Dial)
        (fixed Gate.Dial) Transfer.Prog.empty x (fun i => PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type Housing.Env))) = env ∧ Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Inv.Scale) (fun ρ => ρ.2.I)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed Inv.Scale) (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first (fixed Gate.Dial) x) (Transfer.Prog.Fits
        ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Inv.Scale) (fun ρ => ρ.2.I) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed Inv.Scale)) fun j =>
        Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Inv.Scale) (fun ρ => ρ.2.I) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x)
        (fixed Inv.Scale)) (fixed Gate.Dial) x Gate.Dial (Transfer.tr_std Type Gate.Dial) fun y h => Transfer.doneBase j (Transfer.Prog.Fits ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Inv.Scale) (fun ρ => ρ.2.I)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed Inv.Scale)) (Transfer.Prog.fits ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => Inv.Scale) (fun ρ => ρ.2.I)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed Inv.Scale) (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Gate.Dial)
        (fixed Gate.Dial) Transfer.Prog.empty x (fun i => PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type Inv.Scale))) = i ∧ Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => ρ.2.N)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℕ) (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first (fixed Gate.Dial) x) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Gate.Dial)
        (fun ρ => ℕ) (fun ρ => ρ.2.N) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℕ)) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits
        ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => ρ.2.N) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℕ)) (fixed Gate.Dial) x Gate.Dial (Transfer.tr_std Type Gate.Dial)
        fun y h => Transfer.doneBase j (Transfer.Prog.Fits ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => ρ.2.N) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℕ))
        (Transfer.Prog.fits ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => ρ.2.N) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℕ) (fun i => ⟨PUnit.unit, y i⟩)
        (Transfer.Prog.models_push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x (fun i => PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type ℕ))) = N ∧ Transfer.Prog.read
        ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => ρ.2.n) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℕ) (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first
        (fixed Gate.Dial) x) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => ρ.2.n) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℕ)) fun j =>
        Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => ρ.2.n) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℕ))
        (fixed Gate.Dial) x Gate.Dial (Transfer.tr_std Type Gate.Dial) fun y h => Transfer.doneBase j (Transfer.Prog.Fits ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => ρ.2.n) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial)
        (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℕ)) (Transfer.Prog.fits ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => ρ.2.n) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x)
        (fixed ℕ) (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x (fun i => PUnit.unit) y Transfer.Prog.models_empty h)
        (Transfer.tr_std Type ℕ))) = n ∧ Transfer.Prog.read ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => ρ.2.k) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℕ)
        (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first (fixed Gate.Dial) x) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => ρ.2.k) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial)
        (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℕ)) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => ρ.2.k) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℕ)) (fixed Gate.Dial) x Gate.Dial (Transfer.tr_std Type Gate.Dial) fun y h => Transfer.doneBase j (Transfer.Prog.Fits ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ =>
        ρ.2.k) (Transfer.Prog.push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℕ)) (Transfer.Prog.fits ((_ : PUnit.{1}) × Gate.Dial) (fun ρ => ℕ) (fun ρ => ρ.2.k) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x) (fixed ℕ) (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Gate.Dial) (fixed Gate.Dial) Transfer.Prog.empty x (fun i =>
        PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type ℕ))) = k) (fun i x => x.toEnv = Geo.envelope (q2 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run (q249.run (q264.run
        (q288.run (q301.run i))))))))))))))) (q4 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run (q249.run (q264.run (q288.run (q301.run i))))))))))))))) ∧ x.I = q100 (q124.run (q145.run
        (q159.run (q177.run (q193.run (q224.run (q249.run (q264.run (q288.run (q301.run i)))))))))) ∧ x.N = q81 (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run (q249.run (q264.run (q288.run
        (q301.run i))))))))))) ∧ x.n = q147 (q159.run (q177.run (q193.run (q224.run (q249.run (q264.run (q288.run (q301.run i)))))))) ∧ x.k = q266 (q288.run (q301.run i))) (@Transfer.tr_std q301.stage Type Gate.Dial) q368 :);
        have q381 : (∀ (q370 : ShelfModel.Sample), ∃ (x : Gate.Dial), x.toEnv = Geo.envelope (q2 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run (q249.run (q264.run (q288.run
          (q301.run q370))))))))))))))) (q4 (q35.run (q58.run (q79.run (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run (q249.run (q264.run (q288.run (q301.run q370))))))))))))))) ∧ x.I = q100 (q124.run (q145.run
          (q159.run (q177.run (q193.run (q224.run (q249.run (q264.run (q288.run (q301.run q370)))))))))) ∧ x.N = q81 (q98.run (q124.run (q145.run (q159.run (q177.run (q193.run (q224.run (q249.run (q264.run (q288.run
          (q301.run q370))))))))))) ∧ x.n = q147 (q159.run (q177.run (q193.run (q224.run (q249.run (q264.run (q288.run (q301.run q370)))))))) ∧ x.k = q266 (q288.run (q301.run q370))) := (fun (q370 : ShelfModel.Sample) =>
        let q371 := (q264.run (q288.run (q301.run q370)) :); let q372 := (q224.run (q249.run q371) :); let q373 := (q193.run q372 :); let q374 := (q177.run q373 :); let q375 := (q159.run q374 :); let q376 := (q145.run q375 :);
        let q377 := (q124.run q376 :); let q378 := (q98.run q377 :); let q379 := (q79.run q378 :); (q0 _ _ (q36 (q58.run q379)) (q59 q379) (q80 q378) _ (q99 q377) _ (q125 q376) (q146 q375) _ (q160 q374) (q178 q373) (q194 q372) (q225
        (q249.run q371)) (q250 q371) (q265 (q288.run (q301.run q370))) _ (q289 (q301.run q370)) (q302 q370) :) :); (Transfer.doneBase q301.stage _ (Transfer.finish _ _ q369 q381) :) :); (Transfer.dischargeProof _ _ _ a13 _ q300 q383 :) :);
        (Transfer.dischargeProof _ _ _ a12 _ q287 q384 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q264.stage Type ℕ) q385 :) :); (Transfer.dischargeProof _ _ _ a11 _ q263 q387 :) :);
        (Transfer.dischargeProof _ _ _ a10 _ q248 q388 :) :); (Transfer.dischargeProof _ _ _ a9 _ q223 q389 :) :); (Transfer.dischargeProof _ _ _ a8 _ q192 q390 :) :); (Transfer.dischargeProof _ _ _ a7 _ q176 q391 :) :);
        (Transfer.dischargeProof _ _ _ a6 _ q158 q392 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q145.stage Type ℕ) q393 :) :); (Transfer.dischargeProof _ _ _ a5 _ q144 q395 :) :);
        (Transfer.dischargeProof _ _ _ a4 _ q123 q396 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q98.stage Type Inv.Scale) q397 :) :); (Transfer.dischargeProof _ _ _ a3 _ q97 q399 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q79.stage Type ℕ) q400 :) :); (Transfer.dischargeProof _ _ _ a2 _ q78 q402 :) :); (Transfer.dischargeProof _ _ _ a1 _ q57 q403 :) :); (Transfer.dischargeProof _ _ _ a0 _ q34 q404 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q405 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q407 :)
      exact Transfer.doneClose _ _ q409); clear i hi G a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13; intro capture capture a0 a1 a2 capture a3 i a4 a5 capture a6 a7 a8 a9 a10 a11 capture a12 a13)
  exact ⟨⟨_,_,_,_,_,a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13⟩,rfl,rfl,rfl,rfl,rfl⟩

end Pitch
end OAI.NumberTheory.EllipticRank.Casting
