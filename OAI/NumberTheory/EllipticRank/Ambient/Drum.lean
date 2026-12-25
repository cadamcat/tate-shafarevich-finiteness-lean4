-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Geo.Env
public import OAI.NumberTheory.EllipticRank.Inv.Scale
public import OAI.NumberTheory.EllipticRank.Oracle.Spec
public import OAI.NumberTheory.RankCircuits.Cash.L.NSA

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq

namespace Drum

open Geo (N0)

def J := N0 ^ 6
def M := (2 : ℕˢ) ^ J
def H := (M : ℝˢ) ^ (J ^ 4)
abbrev G := EjN 55
abbrev l := EjN 15
abbrev L := Ej 16
abbrev B := Ej 1

theorem core :
    1 ≤ logHorizonCore ∧ logHorizonCore ≤ (N0 : ℝˢ)^5 := by
  refine ⟨by (set_option backward.isDefEq.respectTransparency false in
              have q2 := of_decide_eq_true (@id (decide (0 < 510000000) = true) rfl)
              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
              let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
              let q5 := Tropic.Step.one q4
              have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 0) logHorizonCore q5) (@Iff.refl _) (toLogHorizonCore q2)
              have q9 := fun (q7 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
              have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => logHorizonCore) fun h => Tropic.Op.sub q4 q5 logHorizonCore) }) 2 (Tropic.Op.sub q4 q5 logHorizonCore) 7 rfl rfl
              have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => logHorizonCore) fun h => Tropic.Op.sub q4 q5 logHorizonCore) }) 1 logHorizonCore 7 rfl rfl
              have q13 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => logHorizonCore) fun h => Tropic.Op.sub q4 q5 logHorizonCore) }) 0 q5 7 rfl rfl
              have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (Tropic.Op.subRow q4 q5 logHorizonCore)
              have q15 := Tropic.Lin.ofZero _ _ true logHorizonCore _ (Tropic.Lin.rzNeg _ _ _ q14)
              have q24 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => logHorizonCore) fun h => Tropic.Op.sub q4 q5 logHorizonCore) }) (Tropic.Pack.plus (Tropic.Pack.plus
                (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
              have q26 := fun (q1 : ¬1 ≤ logHorizonCore) => have q18 := (fun (q16 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q5 logHorizonCore)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q5 _) (@Tropic.Step.sign_cover q4 _ q16)) :);
                have q19 := (Tropic.Lin.ofGood _ _ _ logHorizonCore _ _ _ q11 (Classical.byContradiction q18) :); have q22 := (fun (q10 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) logHorizonCore q5) => have q20 := (Tropic.Lin.plus _ _ _ _
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q10) (Tropic.Pack.spot (Nat.pow 7 2)) q19 :); (Tropic.Lin.finish q4
                ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => logHorizonCore) fun h => Tropic.Op.sub q4 q5 logHorizonCore) }) true logHorizonCore true (Tropic.Pack.spot (Nat.pow 7 1))
                (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 7 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q20) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (@Iff.mp _ _
                (@Tropic.Op.ltNot q4 _ _) logHorizonCore_pos) :) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q13 (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q6) (Tropic.Mag.twoMark q4 (Q 0)) :);
                have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q12 q6 q9 _ q23 q24 :); (Tropic.Mag.finish _ _ q25 :)
              exact Classical.byContradiction q26), ?_⟩
  have n : 1 ≤ (N0 : ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                let q5 := Tropic.Step.one q4
                                have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                let q8 := Tropic.Step.two q4
                                let q9 := Q 510000000
                                let q10 : (Hy ℝ) := hnatCast Geo.n
                                let q11 := q10 ^ 128
                                let q12 : (Tropic.Basis q4) := { base := 2129925, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q9) (Tropic.fork q4 2 (fun h => q10) fun h => q11)) (Tropic.fork q4 5
                                  (Tropic.fork q4 4 (fun h => q10 ^ 1048576) fun h => Tropic.Op.sub q4 (q10 ^ 1048576) q9) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q5 (hnatCast N0)) (Tropic.fork q4 7 (fun h => hnatCast N0) fun h =>
                                  Tropic.Op.sub q4 (hnatCast N0) q11))) }
                                have q13 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q12 0 q5 2129925 rfl rfl)
                                have q14 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q13)
                                let q16 := Tropic.Step.zero q4
                                have q18 := fun (q15 : Tropic.Good q4 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q4 true true q10) (Tropic.Op.ltNot q4 q16 q10) (@And.left _ _ Geo.n_trigger) (Tropic.Step.of_zero q4 q10 true q15)
                                have q19 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q12 2 q10 2129925 rfl rfl) _ _ (Tropic.spot_intro q4 q12 3 q11 2129925 rfl rfl) _ rfl q18
                                have q20 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q19)
                                have q21 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q14 8191) _ (Tropic.Mag.times _ _ _ _ q20 8192)
                                have q22 := Tropic.spot_intro q4 q12 4 (q10 ^ 1048576 :) 2129925 rfl rfl
                                have q24 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 5 _ 2129925 rfl rfl) q9 _
                                  (Tropic.spot_intro q4 q12 1 q9 2129925 rfl rfl) _ _ q22 (@Tropic.Op.subRow q4 _ q9)))
                                have q25 := Tropic.spot_intro q4 q12 5 (Tropic.Op.sub q4 (q10 ^ 1048576) q9 :) 2129925 rfl rfl
                                have q26 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q9) (@And.right _ _ Geo.n_trigger))
                                have q29 := fun (q23 : (¬Tropic.Cmp q4 q8 q9 (q10 ^ 1048576) :)) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2129925 4)))
                                  (Tropic.Lin.ofSmall _ _ true _ true _ _ q22 q23) (Tropic.Pack.spot (Nat.pow 2129925 5)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q25 q26) :);
                                  (Tropic.Lin.finish q4 q12 true q9 true (Tropic.Pack.spot (Nat.pow 2129925 1)) (Tropic.spot_intro q4 q12 1 q9 2129925 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 2129925 5)) (Tropic.Pack.spot (Nat.pow 2129925 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2129925 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 2129925 4))) (Tropic.Pack.spot (Nat.pow 2129925 5)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q27) 0 (@Tropic.checked q4 q12 _ 2129925 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q16 q9) (@And.left _ _
                                  (@Q_large _))) :)
                                have q32 := fun (q30 : Tropic.Good q4 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 q16 q9) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q9 true q30)
                                have q33 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q9 2129925 rfl rfl) _ _ q22 (Classical.byContradiction q29) q32 (Tropic.Mag.rootMark q4 q8)
                                have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 6 _ 2129925 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 7 _ 2129925 rfl rfl) q5 _
                                  (Tropic.spot_intro q4 q12 0 q5 2129925 rfl rfl) (@Tropic.Op.subRow q4 q5 _))) _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 8 _ 2129925 rfl rfl) q11 _
                                  (Tropic.spot_intro q4 q12 3 q11 2129925 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 7 _ 2129925 rfl rfl) (@Tropic.Op.subRow q4 _ q11)))
                                have q42 := Tropic.spot_intro q4 q12 8 (Tropic.Op.sub q4 (hnatCast N0) q11) 2129925 rfl rfl
                                have q43 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q11) Geo.N0_trigger)
                                have q48 := fun (q45 : Tropic.Good q4 true true q11) => have q46 := (Tropic.Step.of_zero q4 q10 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q10 q11 127 rfl) (@Tropic.Step.sign_zero q4 q11
                                  (@Tropic.Step.pow_even q4 q10 q11 64 rfl) q45)) :); (@Iff.mp (0 < q10) (¬Tropic.Good q4 true true q10) (Tropic.Op.ltNot q4 q16 q10) (@And.left _ _ Geo.n_trigger) q46 :)
                                have q54 := fun (q51 : Tropic.Good q4 false false q11) => have q52 := (Tropic.Step.of_zero q4 q10 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q10 q11 127 rfl) q51) :);
                                  (@Iff.mp (0 < q10) (¬Tropic.Good q4 true true q10) (Tropic.Op.ltNot q4 q16 q10) (@And.left _ _ Geo.n_trigger) q52 :)
                                have q58 := @Iff.mp _ (¬Tropic.Cmp q4 q8 q9 q5) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                have q59 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2129925 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2129925 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2129925 0))) 8191) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2129925 2)) 128)
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2129925 3))))) 8192)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2129925 2)) 1048576) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 2129925 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2129925 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2129925 1)))) (Tropic.Pack.times (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 2129925 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2129925 3)))) 8192))))) 2129925 rfl rfl
                                have q61 := fun (q1 : @Not (@LE.le (Hy ℝ) _ 1 (hnatCast N0))) => have q40 := (fun (q38 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q5 (hnatCast N0))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q5 _)
                                  (@Tropic.Step.sign_cover q4 _ q38)) :); have q41 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q4 q12 6 _ 2129925 rfl rfl) (Classical.byContradiction q40) :);
                                  have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 2129925 6)) q41 (Tropic.Pack.spot (Nat.pow 2129925 8)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q42 q43) :); have q50 := (fun
                                  (q34 : ¬Tropic.Cmp q4 q8 q11 q5) => have q36 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q12 0 q5 2129925 rfl rfl) q34 :); have q37 := (Tropic.Lin.plus _ _ _ _ _
                                  (Tropic.Lin.ofZero _ _ true q11 _ q35) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2129925 0))) q36 :); (Tropic.Lin.finish q4 q12 true q11 true (Tropic.Pack.spot (Nat.pow 2129925 3))
                                  (Tropic.spot_intro q4 q12 3 q11 2129925 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2129925 6))
                                  (Tropic.Pack.spot (Nat.pow 2129925 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2129925 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2129925 8))
                                  (Tropic.Pack.spot (Nat.pow 2129925 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2129925 7)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2129925 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 2129925 6)) (Tropic.Pack.spot (Nat.pow 2129925 8)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q44) 0 (@Tropic.checked q4 q12 _ 2129925 rfl rfl) q48 :) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _
                                  (Tropic.spot_intro q4 q12 3 q11 2129925 rfl rfl) _ _ (Tropic.spot_intro q4 q12 0 q5 2129925 rfl rfl) (Classical.byContradiction q50) q54 (Tropic.Mag.rootMark q4 q8) :);
                                  have q56 := (Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.times _ _ _ _ q55 8192) :); have q57 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q12 q8 _ (@Tropic.Mag.ofPow q4 q12 q10 _
                                  (Tropic.spot_intro q4 q12 2 q10 2129925 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 4 _ 2129925 rfl rfl) 1048576 rfl q18)) _ q56 :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                  (Tropic.spot_intro q4 q12 0 q5 2129925 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q9 2129925 rfl rfl) q58 q7 _ (Tropic.Mag.plus _ _ _ _ q21 _ q57) q59 :); (Tropic.Mag.finish _ _ q60 :)
                                exact Classical.byContradiction q61)
  unfold logHorizonCore
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := fixed ℝ
   let q3 := hlog (Q 510000000)
   let q4 := 57 / 100000 * q3
   let q5 := hexp q4
   let q6 : (Hy ℝ) := hnatCast N0
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q8 }
   let q10 := Cash.Proof.pre (hlog q6) 1 Cash.Proof.eps
   let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   have q12 := @Cash.L.linkOne (Obj.El q2) q9 Cash.L.HRules.hyperLaw
   have q13 := Cash.L.packD _ _ (@Cash.Proof.hpos (Obj.El q2) q9 (⟨1, 0, 0⟩) rfl)
   have q14 := @Cash.Proof.cLeaf (Obj.El q2) q9 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne (Obj.El q2) q9) q14
   have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q9 q6) q15 (@Cash.Proof.ajs _ _ _ _)
   have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 n
   have q18 := @Cash.Proof.cLeaf (Obj.El q2) q9 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q19 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q20 := @Cash.Proof.cLeaf (Obj.El q2) q9 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q21 := Cash.Proof.both _ _ _ _ _ _ _ q18 q20 (@Cash.Proof.azl (Obj.El q2) q9 Cash.Proof.z)
   have q22 := @Cash.Proof.cLeaf (Obj.El q2) q9 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q23 := Cash.Proof.both _ _ _ _ _ _ _ q14 q22 (@Cash.Proof.azl (Obj.El q2) q9 Cash.Proof.z)
   have q24 := Cash.L.negD _ _ 6 q23 (Cash.L.negD _ _ 5 q21 (Cash.L.packD _ _ q17))
   have q26 := fun (q7 : Cash.L.D q11 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven _ _ _ q6 _ q11 (@Cash.Proof.normAtom _ _ q6) (@Cash.Proof.normAtom _ _ _)) q12 (@Cash.Proof.left0 _ _ _ _ _ _ _
     (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr (Obj.El q2) q9 q11) _ 1 5 _ (@Cash.L.topD _ _ _) q13 q24 q7 rfl
   have q27 := @Cash.L.unpackD (Obj.El q2) q9 q11 Cash.Proof.Kind.ge (Cash.L.refute _ _ q26)
   have q28 := @Cash.Proof.normAtom (Obj.El q2) q9 (hlog (hnatCast Geo.n))
   let q29 := Cash.Proof.pre (hlog (hnatCast Geo.n)) 1 Cash.Proof.eps
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨128, 0, 0⟩) (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q9 q29) rfl
   have q31 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Obj.El q2) q9 128) q28 q30
   have q32 := @Cash.Proof.cLeaf (Obj.El q2) q9 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q9 (hlog q6)) q32
   let q34 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   have q35 := @Cash.Proof.ajs (Obj.El q2) q9 (Cash.Proof.leaf ⟨128, 0, 0⟩ q29) q34
   have q36 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q31 q33 q35) Geo.hlog_N0_trigger
   have q37 := @Cash.Proof.cLeaf (Obj.El q2) q9 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q38 := @Cash.Proof.cLeaf (Obj.El q2) q9 q29 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
   have q39 := Cash.Proof.both _ _ _ _ _ _ _ q37 q38 (@Cash.Proof.azl (Obj.El q2) q9 Cash.Proof.z)
   have q40 := @Cash.L.unpackD (Obj.El q2) q9 (Cash.Proof.node q11 (Cash.Proof.leaf ⟨0, 128, 0⟩ q29)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q39 (Cash.L.packD _ _ q36))
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨14592, 0, 1032⟩) (⟨14592, 0, 1032⟩) (@Cash.Proof.epsR (Obj.El q2) q9 q10) rfl
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 128, 0⟩) (⟨14592, 0, 1032⟩) (⟨0, 1867776, 1032⟩) (@Cash.Proof.epsR (Obj.El q2) q9 q29) rfl
   have q43 := Cash.Proof.mulL _ _ _ _ _ _ q41 q42 (@Cash.Proof.aj _ _ _ _)
   have q44 := Cash.Proof.preB q6 _ _ _ 1 1 (@Cash.Proof.epsL (Obj.El q2) q9 Cash.Proof.eps)
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
   have q46 := @Cash.Proof.aLeaf (Obj.El q2) q9 q10 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q47 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q9 q6) (@Cash.Proof.normAtom (Obj.El q2) q9 (hlog q6))
   let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q6 2 Cash.Proof.eps)
   have q49 := @Cash.L.linkAtom (Obj.El q2) q9 Cash.L.HRules.hyperLaw q48
   have q50 := @Cash.Proof.cLeaf (Obj.El q2) q9 q10 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q51 := Cash.Proof.pre (Cash.L.Lg q48) 1 Cash.Proof.eps
   let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
   have q53 := Cash.Proof.left0 _ _ _ _ _ q50 (@Cash.Proof.azl (Obj.El q2) q9 q52)
   have q54 := Cash.L.packD _ _ (Cash.L.sqLinked _ _ _ _ _ _ q47 q49 q45 q46 q53)
   have q55 := @Cash.Proof.cLeaf (Obj.El q2) q9 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q56 := Cash.Proof.both _ _ _ _ _ _ _ q50 q55 (@Cash.Proof.azl (Obj.El q2) q9 Cash.Proof.z)
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q9 q10) rfl
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q9 q51) rfl
   have q59 := Cash.Proof.mulL _ _ _ _ _ _ q57 q58 (@Cash.Proof.aj _ _ q11 _)
   have q60 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos (Obj.El q2) q9 (⟨1, 0, 1⟩) rfl) q59 (Cash.L.negD _ _ 4 q56 q54)
   have q61 := @Cash.L.unpackD (Obj.El q2) q9 (Cash.Proof.node q11 (Cash.Proof.leaf ⟨0, 1, 1⟩ q51)) Cash.Proof.Kind.eq q60
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 12500, 1032⟩) (⟨0, 12500, 1032⟩) (@Cash.Proof.epsR (Obj.El q2) q9 q10) rfl
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 12500, 1032⟩) (⟨6250, 0, 1032⟩) (@Cash.Proof.epsR (Obj.El q2) q9 q51) rfl
   have q64 := Cash.Proof.mulL _ _ _ _ _ _ q62 q63 (@Cash.Proof.aj _ _ _ _)
   let q66 := Cash.Proof.pre (hlog q5) 1 Cash.Proof.eps
   let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
   let q68 := Cash.Proof.pre q6 5 Cash.Proof.eps
   let q69 := Cash.Proof.leaf ⟨1, 0, 0⟩ q68
   let q70 := Cash.Proof.pre (Cash.L.Lg q69) 1 Cash.Proof.eps
   let q71 := Cash.Proof.leaf ⟨0, 1, 0⟩ q70
   let q72 := Cash.Proof.node q67 q71
   have q73 := @Cash.L.linkAtom (Obj.El q2) q9 Cash.L.HRules.hyperLaw q69
   have q75 := Cash.Proof.preB q6 _ _ _ 4 1 (@Cash.Proof.epsL (Obj.El q2) q9 Cash.Proof.eps)
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
   let q78 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q6 4 Cash.Proof.eps)
   have q79 := Cash.Proof.preB q6 _ _ _ 2 2 (@Cash.Proof.epsL (Obj.El q2) q9 Cash.Proof.eps)
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
   have q84 := fun (q82 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q47 q12 (@Cash.Proof.left0 _ _ _ _ _ _ _ q18 (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr (Obj.El q2) q9 q11) _ 1 5 _ q82 q13 q24
     (@Cash.L.topD (Obj.El q2) q9 q11) rfl
   have q86 := fun (q81 : Cash.L.D q48 6) => Cash.L.Product.conflict _ _ _ q45 _ _ _ (Cash.L.refute _ _ q84) (Cash.L.refute _ _ q84) q81 rfl
   have q88 := fun (q77 : Cash.L.D q78 6) => Cash.L.Product.conflict _ _ _ q80 _ _ _ (Cash.L.refute _ _ q86) (Cash.L.refute _ _ q86) q77 rfl
   have q90 := fun (q74 : Cash.L.D q69 6) => Cash.L.Product.conflict _ _ _ q76 _ _ _ (Cash.L.refute _ _ q88) (Cash.L.refute _ _ q84) q74 rfl
   have q91 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.powDouble _ _ q6 1 _ q48 (@Cash.Proof.normPowOne _ _ q6 _ (@Cash.Proof.normAtom (Obj.El q2) q9 q6)) q45) q80
   have q92 := Cash.Proof.powSucc _ _ _ _ _ q91 (@Cash.Proof.normAtom (Obj.El q2) q9 q6) q76
   have q93 := @Cash.Proof.cLeaf (Obj.El q2) q9 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q94 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q9 q5) (Cash.Proof.normNeg _ _ _ q92 q93) (@Cash.Proof.aj _ _ _ _)
   have q96 := @Cash.Proof.cLeaf (Obj.El q2) q9 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q97 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q98 := @Cash.Proof.cLeaf (Obj.El q2) q9 q97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q99 := Cash.Proof.both _ _ _ _ _ _ _ q98 q96 (@Cash.Proof.azl (Obj.El q2) q9 Cash.Proof.z)
   have q100 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q9 q5) (@Cash.Proof.normAtom _ _ _)
   have q101 := @Cash.Proof.cLeaf (Obj.El q2) q9 q97 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q102 := @Cash.Proof.left0 (Obj.El q2) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q97) q69 (Cash.Proof.leaf ⟨1, 0, 0⟩ q97) Cash.Proof.z q69 q101 (@Cash.Proof.azl (Obj.El q2) q9 q69)
   have q103 := @Cash.Proof.cLeaf (Obj.El q2) q9 q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q104 := @Cash.Proof.azl (Obj.El q2) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q70)
   have q105 := @Cash.L.topD (Obj.El q2) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q97)
   have q106 := @Cash.Proof.cLeaf (Obj.El q2) q9 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q107 := @Cash.Proof.cLeaf (Obj.El q2) q9 q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q108 := @Cash.Proof.both (Obj.El q2) _ q67 q71 (Cash.Proof.leaf ⟨0, 1, 0⟩ q66) (Cash.Proof.leaf ⟨1, 0, 0⟩ q70) Cash.Proof.z Cash.Proof.z Cash.Proof.z q106 q107 (@Cash.Proof.azl (Obj.El q2) q9 Cash.Proof.z)
   have q112 := @Cash.Proof.hpos (Obj.El q2) q9 (⟨3125, 0, 1032⟩) rfl
   have q113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3125, 0, 1032⟩) (⟨3125, 0, 1032⟩) (@Cash.Proof.epsR (Obj.El q2) q9 q66) (@Eq.refl Bool true)
   have q114 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3125, 0, 1032⟩) (⟨0, 3125, 1032⟩) (@Cash.Proof.epsR (Obj.El q2) q9 q70) (@Eq.refl Bool true)
   let q115 := Cash.Proof.leaf ⟨3125, 0, 1032⟩ q66
   let q116 := Cash.Proof.leaf ⟨0, 3125, 1032⟩ q70
   have q117 := Cash.Proof.mulL _ _ _ _ _ _ q113 q114 (@Cash.Proof.aj (Obj.El q2) q9 q115 q116)
   have q118 := @Cash.L.linkAtom (Obj.El q2) q9 Cash.L.HRules.hyperLaw q78
   have q119 := @Cash.Proof.aLeaf (Obj.El q2) q9 q51 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q120 := @Cash.Proof.cLeaf (Obj.El q2) q9 q51 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q121 := Cash.Proof.pre (Cash.L.Lg q78) 1 Cash.Proof.eps
   let q122 := Cash.Proof.leaf ⟨1, 0, 0⟩ q121
   have q123 := Cash.Proof.left0 _ _ _ _ _ q120 (@Cash.Proof.azl (Obj.El q2) q9 q122)
   have q124 := Cash.L.sqLinked _ _ _ _ _ _ q49 q118 q80 q119 q123
   have q125 := @Cash.Proof.cLeaf (Obj.El q2) q9 q121 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q126 := Cash.Proof.both _ _ _ _ _ _ _ q120 q125 (@Cash.Proof.azl (Obj.El q2) q9 Cash.Proof.z)
   have q127 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q9 q51) rfl
   have q128 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q9 q121) rfl
   have q129 := Cash.Proof.mulL _ _ _ _ _ _ q127 q128 (@Cash.Proof.aj _ _ q52 _)
   have q130 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos (Obj.El q2) q9 (⟨1, 0, 1⟩) rfl) q129 (Cash.L.negD _ _ 4 q126 (Cash.L.packD _ _ q124))
   have q131 := @Cash.L.unpackD (Obj.El q2) q9 (Cash.Proof.node q52 (Cash.Proof.leaf ⟨0, 1, 1⟩ q121)) Cash.Proof.Kind.eq q130
   have q132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 6250, 1032⟩) (⟨0, 6250, 1032⟩) (@Cash.Proof.epsR (Obj.El q2) q9 q51) rfl
   have q133 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 6250, 1032⟩) (⟨3125, 0, 1032⟩) (@Cash.Proof.epsR (Obj.El q2) q9 q121) rfl
   have q134 := Cash.Proof.mulL _ _ _ _ _ _ q132 q133 (@Cash.Proof.aj _ _ _ _)
   have q136 := @Cash.Proof.cLeaf (Obj.El q2) q9 q51 (⟨6250, 0, 1032⟩) (⟨0, 6250, 1032⟩) rfl
   have q137 := @Cash.Proof.right1 (Obj.El q2) _ q116 (Cash.Proof.leaf ⟨0, 6250, 1032⟩ q51) (Cash.Proof.leaf ⟨6250, 0, 1032⟩ q51) Cash.Proof.z q116 q136 (@Cash.Proof.azr (Obj.El q2) q9 q116)
   have q138 := Cash.Proof.right1 _ _ _ _ _ q137 (@Cash.Proof.aj (Obj.El q2) q9 q115 q116)
   let q139 := Cash.Proof.leaf ⟨0, 12500, 1032⟩ q10
   let q140 := Cash.Proof.node q115 q116
   have q141 := Cash.Proof.left1 _ _ _ _ _ q138 (@Cash.Proof.aj (Obj.El q2) q9 q139 q140)
   let q142 := Cash.Proof.leaf ⟨3125, 0, 1032⟩ q121
   have q143 := @Cash.Proof.aj (Obj.El q2) q9 (Cash.Proof.node q139 q140) q142
   have q145 := @Cash.Proof.aLeaf (Obj.El q2) q9 q10 (⟨14592, 0, 1032⟩) (⟨0, 12500, 1032⟩) (⟨2092, 0, 1032⟩) rfl
   let q146 := Cash.Proof.leaf ⟨2092, 0, 1032⟩ q10
   have q147 := Cash.Proof.right0 _ _ _ _ _ q145 (@Cash.Proof.aj (Obj.El q2) q9 q146 q140)
   let q148 := Cash.Proof.leaf ⟨0, 1867776, 1032⟩ q29
   have q149 := @Cash.Proof.aj (Obj.El q2) q9 (Cash.Proof.node q146 q140) (Cash.Proof.node q148 q142)
   have q150 := Cash.Proof.both _ _ _ _ _ _ _ q147 (@Cash.Proof.aj (Obj.El q2) q9 q148 q142) q149
   have q152 := @Cash.Proof.hpos (Obj.El q2) q9 (⟨1, 0, 1048575⟩) rfl
   have q153 := @Cash.Proof.cLeaf (Obj.El q2) q9 q29 (⟨1048576, 0, 0⟩) (⟨0, 1048576, 0⟩) rfl
   have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q9 q29) rfl
   have q155 := Cash.Proof.normMul _ _ _ _ _ q28 (@Cash.Proof.normNat (Obj.El q2) q9 1048576) q154
   let q156 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q157 := @Cash.Proof.ajs (Obj.El q2) q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q156) (Cash.Proof.leaf ⟨0, 1048576, 0⟩ q29)
   have q158 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q9 q3) (Cash.Proof.normNeg _ _ _ q155 q153) q157
   have q159 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q158 Geo.hlog_n_trigger
   have q160 := @Cash.Proof.cLeaf (Obj.El q2) q9 q29 (⟨0, 1048576, 0⟩) (⟨1048576, 0, 0⟩) rfl
   have q161 := @Cash.Proof.cLeaf (Obj.El q2) q9 q156 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q162 := @Cash.Proof.both (Obj.El q2) _ (Cash.Proof.leaf ⟨0, 1048576, 0⟩ q29) (Cash.Proof.leaf ⟨1, 0, 0⟩ q156) (Cash.Proof.leaf ⟨1048576, 0, 0⟩ q29) (Cash.Proof.leaf ⟨0, 1, 0⟩ q156) Cash.Proof.z Cash.Proof.z Cash.Proof.z q160 q161
     (@Cash.Proof.azl (Obj.El q2) q9 Cash.Proof.z)
   have q163 := Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1, 0, 1048575⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q9 q29) rfl
   have q164 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1048575⟩) (⟨0, 1, 1048575⟩) (@Cash.Proof.epsR (Obj.El q2) q9 q156) (@Eq.refl Bool true)
   let q165 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
   let q166 := Cash.Proof.leaf ⟨0, 1, 1048575⟩ q156
   have q167 := Cash.Proof.mulL _ _ _ _ _ _ q163 q164 (@Cash.Proof.aj (Obj.El q2) q9 q165 q166)
   have q168 := Cash.L.posScaleD _ _ _ 4 q152 q167 (Cash.L.negD _ _ 4 q162 (Cash.L.packD _ _ q159))
   have q169 := @Cash.L.unpackD (Obj.El q2) q9 (Cash.Proof.node q165 q166) Cash.Proof.Kind.eq q168
   have q170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1867776, 0, 1032⟩) (⟨1867776, 0, 1032⟩) (@Cash.Proof.epsR (Obj.El q2) q9 q29) rfl
   have q171 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1048575⟩) (⟨1867776, 0, 1032⟩) (⟨0, 57, 33055⟩) (@Cash.Proof.epsR (Obj.El q2) q9 q156) rfl
   have q172 := @Cash.Proof.aj (Obj.El q2) q9 (Cash.Proof.leaf ⟨1867776, 0, 1032⟩ q29) (Cash.Proof.leaf ⟨0, 57, 33055⟩ q156)
   have q173 := Cash.Proof.heqMul _ _ _ q169 (Cash.Proof.mulL _ _ _ _ _ _ q170 q171 q172)
   have q174 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨1, 0, 99999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q9 Cash.Proof.eps) rfl
   have q175 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (Obj.El q2) q9 100000) q174
   have q176 := Cash.Proof.mLeaf _ _ _ (⟨57, 0, 0⟩) (⟨1, 0, 99999⟩) (⟨57, 0, 99999⟩) (@Cash.Proof.epsL (Obj.El q2) q9 Cash.Proof.eps) rfl
   have q177 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Obj.El q2) q9 57) q175 q176
   have q178 := Eq.trans (@Cash.Rules.div_rule (Obj.El q2) q9 57 100000) q177
   have q179 := Cash.Proof.mLeaf _ _ _ (⟨57, 0, 99999⟩) (⟨1, 0, 0⟩) (⟨57, 0, 99999⟩) (@Cash.Proof.epsL (Obj.El q2) q9 q156) (@Eq.refl Bool true)
   have q180 := @Cash.Proof.normMul (Obj.El q2) _ (57 / 100000) q3 (Cash.Proof.leaf ⟨57, 0, 99999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q156) (Cash.Proof.leaf ⟨57, 0, 99999⟩ q156) q178 (@Cash.Proof.normAtom (Obj.El q2) q9 q3) q179
   have q181 := Cash.Proof.normSub _ _ _ _ _ q180 (@Cash.Proof.normNeg _ _ _ q67 _ (@Cash.Proof.normAtom _ _ _) q106) (@Cash.Proof.ajs _ _ _ _)
   have q182 := @And.right (0 < q5) (hlog q5 = q4) (Cash.L.HRules.exp q4)
   have q183 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q181 q182
   have q184 := @Cash.Proof.cLeaf (Obj.El q2) q9 q156 (⟨57, 0, 99999⟩) (⟨0, 57, 99999⟩) rfl
   have q185 := @Cash.Proof.both (Obj.El q2) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q66) (Cash.Proof.leaf ⟨57, 0, 99999⟩ q156) q67 (Cash.Proof.leaf ⟨0, 57, 99999⟩ q156) Cash.Proof.z Cash.Proof.z Cash.Proof.z q103 q184 (@Cash.Proof.azl
     (Obj.El q2) q9 Cash.Proof.z)
   have q186 := @Cash.L.unpackD (Obj.El q2) q9 (Cash.Proof.node q67 (Cash.Proof.leaf ⟨0, 57, 99999⟩ q156)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q185 (Cash.L.packD _ _ q183))
   have q187 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3125, 1032⟩) (⟨0, 3125, 1032⟩) (@Cash.Proof.epsR (Obj.El q2) q9 q66) rfl
   have q188 := Cash.Proof.mLeaf _ _ _ (⟨0, 57, 99999⟩) (⟨0, 3125, 1032⟩) (⟨57, 0, 33055⟩) (@Cash.Proof.epsR (Obj.El q2) q9 q156) rfl
   have q189 := @Cash.Proof.aj (Obj.El q2) q9 (Cash.Proof.leaf ⟨0, 3125, 1032⟩ q66) (Cash.Proof.leaf ⟨57, 0, 33055⟩ q156)
   have q190 := Cash.Proof.heqMul _ _ _ q186 (Cash.Proof.mulL _ _ _ _ _ _ q187 q188 q189)
   have q191 := Cash.Proof.hadd _ _ _ _ _ q173 q190 (@Cash.Proof.right1 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q156 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _))
   let q193 := Cash.Proof.node (Cash.Proof.node q11 q71) q122
   have q194 := @Cash.L.weaken (Obj.El q2) _ q69 1 3 rfl (Cash.L.refute _ _ q90)
   have q195 := @Cash.Proof.cLeaf (Obj.El q2) q9 q121 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q196 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.left0 _ _ q34 _ q11 _ _ q37 q104) q195 (@Cash.Proof.azr _ _ _)
   have q197 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q118 q47 q73 q76 (@Cash.Proof.ajs (Obj.El q2) q9 q122 q11) q196
   have q199 := fun (q192 : Cash.L.D q193 3) => have q198 := (Cash.L.negD _ _ _ (@Cash.Proof.both _ _ _ q122 _ _ _ _ _ (@Cash.Proof.both _ _ q11 q71 q34 _ _ _ _ q32 q107 (@Cash.Proof.azl (Obj.El q2) q9 Cash.Proof.z)) q125 (@Cash.Proof.azl
     (Obj.El q2) q9 Cash.Proof.z)) q192 :); (Cash.L.orClash _ _ _ _ q197 q194 q198 :)
   have q200 := @Cash.L.unpackD (Obj.El q2) q9 q193 Cash.Proof.Kind.eq (Cash.L.refute _ _ q199)
   have q201 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3125, 1032⟩) (⟨0, 3125, 1032⟩) (@Cash.Proof.epsR (Obj.El q2) q9 q121) rfl
   have q202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3125, 1032⟩) (⟨0, 3125, 1032⟩) (@Cash.Proof.epsR (Obj.El q2) q9 q10) rfl
   have q203 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 3125, 1032⟩) (⟨3125, 0, 1032⟩) (@Cash.Proof.epsR (Obj.El q2) q9 q70) rfl
   let q204 := Cash.Proof.leaf ⟨0, 3125, 1032⟩ q10
   let q205 := Cash.Proof.leaf ⟨3125, 0, 1032⟩ q70
   have q206 := Cash.Proof.mulL _ _ _ _ _ _ q202 q203 (@Cash.Proof.aj (Obj.El q2) q9 q204 q205)
   have q207 := @Cash.Proof.aj (Obj.El q2) q9 (Cash.Proof.node q204 q205) (Cash.Proof.leaf ⟨0, 3125, 1032⟩ q121)
   have q208 := Cash.Proof.heqMul _ _ _ q200 (Cash.Proof.mulL _ _ _ _ _ _ q206 q201 q207)
   have q209 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q191 q208 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 _ _ q204 q205 _ _ _ (@Cash.Proof.aj _ _ _ q205) (@Cash.Proof.aj _ _ q204 _)) (@Cash.Proof.aj _ _ _ _)
     (@Cash.Proof.aj _ _ _ _))
   have q210 := @Cash.Proof.aLeaf (Obj.El q2) q9 q10 (⟨2092, 0, 1032⟩) (⟨0, 3125, 1032⟩) (⟨0, 1, 0⟩) rfl
   have q211 := @Cash.Proof.cLeaf (Obj.El q2) q9 q66 (⟨3125, 0, 1032⟩) (⟨0, 3125, 1032⟩) rfl
   have q212 := @Cash.Proof.cLeaf (Obj.El q2) q9 q70 (⟨0, 3125, 1032⟩) (⟨3125, 0, 1032⟩) rfl
   have q213 := @Cash.Proof.both (Obj.El q2) _ q115 q116 (Cash.Proof.leaf ⟨0, 3125, 1032⟩ q66) q205 Cash.Proof.z Cash.Proof.z Cash.Proof.z q211 q212 (@Cash.Proof.azl (Obj.El q2) q9 Cash.Proof.z)
   have q214 := Cash.Proof.both _ _ _ _ _ _ _ q210 q213 (@Cash.Proof.azr (Obj.El q2) q9 q34)
   have q215 := @Cash.Proof.cLeaf (Obj.El q2) q9 q29 (⟨0, 1867776, 1032⟩) (⟨1867776, 0, 1032⟩) rfl
   have q216 := @Cash.Proof.cLeaf (Obj.El q2) q9 q121 (⟨3125, 0, 1032⟩) (⟨0, 3125, 1032⟩) rfl
   have q217 := Cash.Proof.both _ _ _ _ _ _ _ q215 q216 (@Cash.Proof.azl (Obj.El q2) q9 Cash.Proof.z)
   have q218 := Cash.Proof.both _ _ _ _ _ _ _ q214 q217 (@Cash.Proof.azr (Obj.El q2) q9 q34)
   have q221 := fun (q1 : (¬q5 ≤ q6 ^ 5 :)) => have q95 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q94 (Cash.Proof.negLE _ _ _ q1) :); have q110 := (fun (q65 : Cash.L.D q72 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q73 q100 q102
     (Cash.Proof.left0 _ _ _ _ _ q103 q104) _ _ 2 5 (Cash.L.refute _ _ q90) q105 (Cash.L.negD _ _ 1 q99 (Cash.L.packD _ _ q95)) (Cash.L.negD _ _ _ q108 q65) (@Eq.refl Bool true) :); have q111 := (@Cash.L.unpackD
     (Obj.El q2) q9 q72 Cash.Proof.Kind.gt (Cash.L.refute _ _ q110) :); have q135 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q111 q112 q117) (Cash.Proof.heqMul _ _ _ q131 q134)
     (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ q115 q116 _ _ _ (@Cash.Proof.aj _ _ q116 _) (@Cash.Proof.aj _ _ q115 _)) (@Cash.Proof.aj _ _ _ _)) :); have q144 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
     (Cash.Proof.heqMul _ _ _ q61 q64) q135 (Cash.Proof.right0 _ _ _ _ _ q141 q143) :); have q151 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q40 q43) q144 q150 :);
     have q219 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q151 q209 q218 :); have q220 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q27 q219 q32 :); (Cash.Proof.hfalse q220 :)
   exact Classical.byContradiction q221)

theorem jtr : (J : ℝˢ) = (N0 : ℝˢ)^6 := hnatCast_pow _ _

theorem age : 1 ≤ logHorizonCore ∧ logHorizonCore ≺ (J : ℝˢ) := by
  rw [jtr]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : (Hy ℝ) := hnatCast N0 ^ 6
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.two q6
   let q8 := Tropic.Step.one q6
   have q11 := fun (q9 : Tropic.Good q6 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q9)
   let q12 := Q 510000000
   let q13 : (Hy ℝ) := hnatCast Geo.n
   let q14 := q13 ^ 128
   let q15 : (Tropic.Basis q6) := { base := 6414349, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => logHorizonCore) fun h => hnatCast N0)) (Tropic.fork q6 3 (fun h => q3)
                                      (Tropic.fork q6 4 (fun h => hnatCast N0 ^ 5) fun h => q12))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q13) (Tropic.fork q6 7 (fun h => q14) fun h => q13 ^ 1048576)) (Tropic.fork q6 10
     (Tropic.fork q6 9 (fun h => Tropic.Op.sub q6 (hnatCast N0) q14) fun h => Tropic.Op.sub q6 (q13 ^ 1048576) q12) (Tropic.fork q6 11 (fun h => Tropic.Op.sub q6 q8 logHorizonCore) fun h => Tropic.Op.sub q6 logHorizonCore
     (hnatCast N0 ^ 5)))) }
   have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q15 0 q8 6414349 rfl rfl)
   have q17 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q16)
   have q18 := Tropic.spot_intro q6 q15 2 (hnatCast N0) 6414349 rfl rfl
   have q20 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 9 _ 6414349 rfl rfl) q14 _ (Tropic.spot_intro q6 q15 7 q14 6414349 rfl rfl) _ _ q18
     (@Tropic.Op.subRow q6 _ q14)))
   have q21 := Tropic.spot_intro q6 q15 9 (Tropic.Op.sub q6 (hnatCast N0) q14) 6414349 rfl rfl
   have q22 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q14) Geo.N0_trigger)
   let q25 := Tropic.Step.zero q6
   have q28 := fun (q24 : Tropic.Good q6 true true q14) => have q26 := (Tropic.Step.of_zero q6 q13 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q13 q14 127 rfl) (@Tropic.Step.sign_zero q6 q14
     (@Tropic.Step.pow_even q6 q13 q14 64 rfl) q24)) :); (@Iff.mp (0 < q13) (¬Tropic.Good q6 true true q13) (Tropic.Op.ltNot q6 q25 q13) (@And.left _ _ Geo.n_trigger) q26 :)
   have q30 := fun (q19 : ¬Tropic.Cmp q6 q7 q14 (hnatCast N0)) => have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414349 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q18 q19) (Tropic.Pack.spot
     (Nat.pow 6414349 9)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q21 q22) :); (Tropic.Lin.finish q6 q15 true q14 true (Tropic.Pack.spot (Nat.pow 6414349 7)) (Tropic.spot_intro q6 q15 7 q14 6414349 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6414349 9)) (Tropic.Pack.spot (Nat.pow 6414349 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 6414349 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414349 2))) (Tropic.Pack.spot (Nat.pow 6414349 9))))
                                                                             (Tropic.Lin.plus _ _ _ _ _ q20 _ q23) 0 (@Tropic.checked q6 q15 _ 6414349 rfl rfl) q28 :)
   have q34 := fun (q31 : Tropic.Good q6 false false q14) => have q32 := (Tropic.Step.of_zero q6 q13 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q13 q14 127 rfl) q31) :);
     (@Iff.mp (0 < q13) (¬Tropic.Good q6 true true q13) (Tropic.Op.ltNot q6 q25 q13) (@And.left _ _ Geo.n_trigger) q32 :)
   have q35 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q34
   have q36 := Tropic.Mag.ofPow _ _ _ _ q18 _ _ (Tropic.spot_intro q6 q15 3 q3 6414349 rfl rfl) _ rfl q35
   have q37 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q36)
   have q38 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q17 4093) _ (Tropic.Mag.times _ _ _ _ q37 4096)
   have q39 := Tropic.spot_intro q6 q15 1 logHorizonCore 6414349 rfl rfl
   have q45 := fun (q43 : Tropic.Good q6 false false q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q34 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q3 5 rfl) q43)
   have q49 := fun (q47 : Tropic.Good q6 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q6 true true q13) (Tropic.Op.ltNot q6 q25 q13) (@And.left _ _ Geo.n_trigger) (Tropic.Step.of_zero q6 q13 true q47)
   have q50 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q15 6 q13 6414349 rfl rfl) _ _ (Tropic.spot_intro q6 q15 7 q14 6414349 rfl rfl) _ rfl q49
   have q51 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q50)
   have q53 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q6 q15 q7 _ (@Tropic.Mag.ofPow q6 q15 q13 _ (Tropic.spot_intro q6 q15 6 q13 6414349 rfl rfl) _ _ (@Tropic.spot_intro q6 q15 8 _ 6414349 rfl rfl) 1048576 rfl q49)) 3
   have q54 := Tropic.Mag.strong _ _ q7 _ _ _ (Tropic.spot_intro q6 q15 0 q8 6414349 rfl rfl) _ _ (Tropic.spot_intro q6 q15 5 q12 6414349 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q11
   have q55 := Tropic.Mag.plus _ _ _ _ q53 _ (Tropic.Mag.times _ _ _ _ q54 2)
   have q56 := Tropic.spot_intro q6 q15 8 (q13 ^ 1048576 :) 6414349 rfl rfl
   have q58 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 10 _ 6414349 rfl rfl) q12 _ (Tropic.spot_intro q6 q15 5 q12 6414349 rfl rfl) _ _ q56
     (@Tropic.Op.subRow q6 _ q12)))
   have q59 := Tropic.spot_intro q6 q15 10 (Tropic.Op.sub q6 (q13 ^ 1048576) q12 :) 6414349 rfl rfl
   have q60 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q12) (@And.right _ _ Geo.n_trigger))
   have q63 := fun (q57 : (¬Tropic.Cmp q6 q7 q12 (q13 ^ 1048576) :)) => have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414349 8))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q56 q57) (Tropic.Pack.spot
     (Nat.pow 6414349 10)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q59 q60) :); (Tropic.Lin.finish q6 q15 true q12 true (Tropic.Pack.spot (Nat.pow 6414349 5)) (Tropic.spot_intro q6 q15 5 q12 6414349 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6414349 10)) (Tropic.Pack.spot (Nat.pow 6414349 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 6414349 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414349 8))) (Tropic.Pack.spot (Nat.pow 6414349 10))))
                                                                              (Tropic.Lin.plus _ _ _ _ _ q58 _ q61) 0 (@Tropic.checked q6 q15 _ 6414349 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 q25 q12) (@And.left _ _ (@Q_large _))) :)
   have q66 := fun (q64 : Tropic.Good q6 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q6 true true q12) (Tropic.Op.ltNot q6 q25 q12) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q12 true q64)
   have q67 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 5 q12 6414349 rfl rfl) _ _ q56 (Classical.byContradiction q63) q66 (Tropic.Mag.rootMark q6 q7)
   have q69 := Tropic.spot_intro q6 q15 11 (Tropic.Op.sub q6 q8 logHorizonCore) 6414349 rfl rfl
   have q70 := @Iff.mp (1 ≤ logHorizonCore) (Tropic.Good q6 true true (Tropic.Op.sub q6 q8 logHorizonCore)) (Tropic.Op.leSub q6 q8 logHorizonCore) (@And.left _ _ core)
   have q74 := fun (q68 : ¬Tropic.Promo q6 true q8 logHorizonCore) => have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414349 1))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q39 q68) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6414349 11))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q69 q70) :); have q72 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q15 _ q8 _ (@Tropic.Lin.radd q6 q15 _ _
     (@Tropic.spot_intro q6 q15 11 _ 6414349 rfl rfl) _ _ q39 q8 _ (Tropic.spot_intro q6 q15 0 q8 6414349 rfl rfl) (@Tropic.Op.subRow q6 q8 _))) _ q71 :);
     (Tropic.Lin.finish q6 q15 true q8 true (Tropic.Pack.spot (Nat.pow 6414349 0)) (Tropic.spot_intro q6 q15 0 q8 6414349 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6414349 11))
        (Tropic.Pack.spot (Nat.pow 6414349 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414349 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414349 1))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 6414349 11))))) q72 0 (@Tropic.checked q6 q15 _ 6414349 rfl rfl) (Tropic.Step.pos_one q6) :)
   have q75 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q74)
   have q80 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q12 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q81 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6414349 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414349 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414349 0))) 4093) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6414349 2)) 6) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6414349 3))))) 4096)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6414349 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414349 3)))) 4096) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6414349 6)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414349 7))))) 24576))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6414349 6)) 1048576) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414349 8)))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6414349 5)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6414349 0)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6414349 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414349 5)))) 3) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6414349 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414349 7)))) 24576) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6414349 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6414349 1)))) 4096)))))) 6414349 rfl rfl
   have q84 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q6 q15 q7 _ (@Tropic.Mag.ofPow q6 q15 _ _ q18 _ _ (@Tropic.spot_intro q6 q15 4 _ 6414349 rfl rfl) 5 rfl q35)) 6
   have q85 := Tropic.spot_intro q6 q15 4 ((hnatCast N0 ^ 5 : (Obj.El (fixed ℝ))) :) 6414349 rfl rfl
   have q87 := Tropic.spot_intro q6 q15 12 (Tropic.Op.sub q6 logHorizonCore (hnatCast N0 ^ 5) :) 6414349 rfl rfl
   have q88 := Tropic.Op.leSub q6 logHorizonCore ((hnatCast N0 ^ 5 : (Obj.El (fixed ℝ))) :)
   have q89 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 logHorizonCore (hnatCast N0 ^ 5)) :) q88 (@And.right _ _ core)
   have q90 := Tropic.Lin.ofGood _ _ _ logHorizonCore _ _ _ q87 q89
   have q93 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q74)
   have q95 := fun (q86 : (¬Tropic.Cmp q6 q7 logHorizonCore (hnatCast N0 ^ 5) :)) => have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414349 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q85 q86)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414349 12))) q90 :); have q92 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q15 _ _ _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 12 _ 6414349 rfl rfl) _ _ q85 _ _ q39
     (@Tropic.Op.subRow q6 _ _))) _ q91 :); (Tropic.Lin.finish q6 q15 true logHorizonCore true (Tropic.Pack.spot (Nat.pow 6414349 1)) q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6414349 12))
                                               (Tropic.Pack.spot (Nat.pow 6414349 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414349 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414349 4))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 6414349 12))))) q92 0 (@Tropic.checked q6 q15 _ 6414349 rfl rfl) q93 :)
   have q96 := Tropic.Mag.weak _ _ _ _ _ _ q39 _ _ q85 (Classical.byContradiction q95) (Tropic.Step.cmp_link _ q7 _ _ q75 q11) (Tropic.Mag.rootMark q6 q7)
   have q97 := Tropic.Mag.plus _ _ _ _ q84 _ (Tropic.Mag.times _ _ _ _ q96 6)
   have q100 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6414349 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414349 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 6414349 0)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6414349 2)) 6) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414349 3))))) 5)) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6414349 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414349 3)))) 5) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 6414349 2)) 5) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414349 4)))) 6) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6414349 4)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6414349 1)))) 6))))) 6414349 rfl rfl
   have q102 := fun (q1 : ¬(1 ≤ logHorizonCore ∧ Much 2 logHorizonCore q3)) => have q42 := (fun (q40 : ¬Tropic.Cmp q6 q7 q3 logHorizonCore) => q1 (@And.intro _ _ (@And.left _ _ core) (@Iff.mpr _ _ (@Iff.refl _) q40)) :);
     have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 3 q3 6414349 rfl rfl) _ _ q39 (Classical.byContradiction q42) q45 (Tropic.Mag.rootMark q6 q7) :); have q52 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q46 4096) _ (Tropic.Mag.times _ _ _ _ q51 24576) :); have q83 := (fun (q4 : Tropic.Cmp q6 q7 logHorizonCore q8) => have q76 := (Tropic.Mag.weak _ _ _ _ _ _ q39 _ _
     (Tropic.spot_intro q6 q15 0 q8 6414349 rfl rfl) q4 (Tropic.Step.cmp_link _ q7 _ _ q75 q11) (Tropic.Mag.rootMark q6 q7) :); have q77 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q15 q7 _ (@Tropic.Mag.weak q6 q15 q7 q7 q14 _
     (Tropic.spot_intro q6 q15 7 q14 6414349 rfl rfl) _ _ q18 (Classical.byContradiction q30) q34 (Tropic.Mag.rootMark q6 q7)) 24576) _ (Tropic.Mag.times _ _ _ _ q76 4096) :); have q78 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q67 3) _ q77 :); have q79 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q38 _ q52) _ (Tropic.Mag.plus _ _ _ _ q55 _ q78) :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q15 0 q8 6414349 rfl rfl) _ _ (Tropic.spot_intro q6 q15 5 q12 6414349 rfl rfl) q80 q11 _ q79 q81 :); (Tropic.Mag.finish _ _ q82 :) :); have q98 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q6 q15 q7 _ q46 5) _ q97 :); have q99 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q15 q7 _ (@Tropic.Mag.ofUnit q6 q15 q7 _ q16) _ (@Tropic.Mag.times q6 q15 q7 _ q37 5)) _ q98 :);
     have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q8 6414349 rfl rfl) _ _ q39 q83 q11 _ q99 q100 :); (Tropic.Mag.finish _ _ q101 :)
   exact Classical.byContradiction q102)

set_option maxHeartbeats 4000000 in
theorem width : Oracle.width ≤ (M : ℝˢ) := by
  unfold Oracle.width M J
  have n : 1000000 ≤ (N0 : ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                      let q6 := Tropic.Step.one q5
                                      have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                      let q9 := Tropic.Step.two q5
                                      let q10 := Q 510000000
                                      let q11 : (Hy ℝ) := hnatCast Geo.n
                                      let q12 := q11 ^ 128
                                      let q13 : (Tropic.Basis q5) := { base := 2129925, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q10) (Tropic.fork q5 2 (fun h => q11) (Tropic.fork q5 3 (fun h =>
                                                                         q12) fun h => q11 ^ 1048576))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Tropic.Op.sub q5 (q11 ^ 1048576) q10) fun h => 1000000) (Tropic.fork q5 7 (fun h =>
                                        Tropic.Op.sub q5 1000000 (hnatCast N0)) (Tropic.fork q5 8 (fun h => hnatCast N0) fun h => Tropic.Op.sub q5 (hnatCast N0) q12))) }
                                      have q14 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q13 0 q6 2129925 rfl rfl)
                                      have q15 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q14)
                                      let q17 := Tropic.Step.zero q5
                                      have q19 := fun (q16 : Tropic.Good q5 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q5 true true q11) (Tropic.Op.ltNot q5 q17 q11) (@And.left _ _ Geo.n_trigger)
                                        (Tropic.Step.of_zero q5 q11 true q16)
                                      have q20 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q13 2 q11 2129925 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q12 2129925 rfl rfl) _ rfl q19
                                      have q21 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q20)
                                      have q22 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q15 8191) _ (Tropic.Mag.times _ _ _ _ q21 8192)
                                      have q23 := Tropic.spot_intro q5 q13 4 (q11 ^ 1048576 :) 2129925 rfl rfl
                                      have q25 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 5 _ 2129925 rfl rfl) q10 _
                                        (Tropic.spot_intro q5 q13 1 q10 2129925 rfl rfl) _ _ q23 (@Tropic.Op.subRow q5 _ q10)))
                                      have q26 := Tropic.spot_intro q5 q13 5 (Tropic.Op.sub q5 (q11 ^ 1048576) q10 :) 2129925 rfl rfl
                                      have q27 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q10) (@And.right _ _ Geo.n_trigger))
                                      have q30 := fun (q24 : (¬Tropic.Cmp q5 q9 q10 (q11 ^ 1048576) :)) => have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2129925 4)))
                                        (Tropic.Lin.ofSmall _ _ true _ true _ _ q23 q24) (Tropic.Pack.spot (Nat.pow 2129925 5)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q26 q27) :);
                                        (Tropic.Lin.finish q5 q13 true q10 true (Tropic.Pack.spot (Nat.pow 2129925 1)) (Tropic.spot_intro q5 q13 1 q10 2129925 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 2129925 5)) (Tropic.Pack.spot (Nat.pow 2129925 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2129925 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 2129925 4))) (Tropic.Pack.spot (Nat.pow 2129925 5)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q28) 0 (@Tropic.checked q5 q13 _ 2129925 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q17 q10)
                                        (@And.left _ _ (@Q_large _))) :)
                                      have q33 := fun (q31 : Tropic.Good q5 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q5 true true q10) (Tropic.Op.ltNot q5 q17 q10) (@And.left _ _ (@Q_large _))
                                        (Tropic.Step.of_zero q5 q10 true q31)
                                      have q34 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q10 2129925 rfl rfl) _ _ q23 (Classical.byContradiction q30) q33 (Tropic.Mag.rootMark q5 q9)
                                      have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 7 _ 2129925 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 8 _ 2129925 rfl rfl) _ _
                                        (@Tropic.spot_intro q5 q13 6 _ 2129925 rfl rfl) (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 9 _ 2129925 rfl rfl) q12 _
                                        (Tropic.spot_intro q5 q13 3 q12 2129925 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 8 _ 2129925 rfl rfl) (@Tropic.Op.subRow q5 _ q12)))
                                      have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.rscale q5 q13 _ _ (@Tropic.spot_intro q5 q13 6 _ 2129925 rfl rfl) q6 _
                                        (Tropic.spot_intro q5 q13 0 q6 2129925 rfl rfl) 1 1000000 (@Tropic.Op.castRow q5 1000000))) _ q36
                                      have q45 := Tropic.spot_intro q5 q13 9 (Tropic.Op.sub q5 (hnatCast N0) q12) 2129925 rfl rfl
                                      have q46 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q12) Geo.N0_trigger)
                                      have q51 := fun (q48 : Tropic.Good q5 true true q12) => have q49 := (Tropic.Step.of_zero q5 q11 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q11 q12 127 rfl) (@Tropic.Step.sign_zero q5 q12
                                        (@Tropic.Step.pow_even q5 q11 q12 64 rfl) q48)) :); (@Iff.mp (0 < q11) (¬Tropic.Good q5 true true q11) (Tropic.Op.ltNot q5 q17 q11) (@And.left _ _ Geo.n_trigger) q49 :)
                                      have q57 := fun (q54 : Tropic.Good q5 false false q12) => have q55 := (Tropic.Step.of_zero q5 q11 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q11 q12 127 rfl) q54) :);
                                        (@Iff.mp (0 < q11) (¬Tropic.Good q5 true true q11) (Tropic.Op.ltNot q5 q17 q11) (@And.left _ _ Geo.n_trigger) q55 :)
                                      have q61 := @Iff.mp _ (¬Tropic.Cmp q5 q9 q10 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                      have q62 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2129925 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2129925 0)))) (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2129925 0))) 8191) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 2129925 2)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2129925 3))))) 8192)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2129925 2)) 1048576)
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2129925 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2129925 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2129925 1))))
                                        (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2129925 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2129925 3)))) 8192))))) 2129925 rfl rfl
                                      have q64 := fun (q1 : @Not (@LE.le (Hy ℝ) _ 1000000 (hnatCast N0))) => have q43 := (fun (q41 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 1000000 (hnatCast N0))) => q1 (@Iff.mpr _ _
                                        (@Tropic.Op.leSub q5 _ _) (@Tropic.Step.sign_cover q5 _ q41)) :); have q44 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q5 q13 7 _ 2129925 rfl rfl) (Classical.byContradiction q43) :);
                                        have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 2129925 7)) q44 (Tropic.Pack.spot (Nat.pow 2129925 9)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q45 q46) :); have q53 := (fun
                                        (q35 : ¬Tropic.Cmp q5 q9 q12 q6) => have q38 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q13 0 q6 2129925 rfl rfl) q35 :); have q39 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 2129925 0))) q38 1000000 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q37) _ q39 :); (Tropic.Lin.finish q5 q13 true q12 true
                                        (Tropic.Pack.spot (Nat.pow 2129925 3)) (Tropic.spot_intro q5 q13 3 q12 2129925 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                        (Tropic.Pack.spot (Nat.pow 2129925 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2129925 0)) 1000000)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2129925 7)) (Tropic.Pack.spot (Nat.pow 2129925 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2129925 6))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2129925 9)) (Tropic.Pack.spot (Nat.pow 2129925 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2129925 8))))))) (Tropic.Pack.times (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 2129925 0))) 1000000)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2129925 7)) (Tropic.Pack.spot (Nat.pow 2129925 9)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q47) 0
                                        (@Tropic.checked q5 q13 _ 2129925 rfl rfl) q51 :) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 3 q12 2129925 rfl rfl) _ _ (Tropic.spot_intro q5 q13 0 q6 2129925 rfl rfl)
                                        (Classical.byContradiction q53) q57 (Tropic.Mag.rootMark q5 q9) :); have q59 := (Tropic.Mag.plus _ _ _ _ q34 _ (Tropic.Mag.times _ _ _ _ q58 8192) :); have q60 := (Tropic.Mag.plus _ _ _ _
                                        (@Tropic.Mag.ofUnit q5 q13 q9 _ (@Tropic.Mag.ofPow q5 q13 q11 _ (Tropic.spot_intro q5 q13 2 q11 2129925 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 4 _ 2129925 rfl rfl) 1048576 rfl q19)) _ q59 :);
                                        have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q6 2129925 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q10 2129925 rfl rfl) q61 q8 _ (Tropic.Mag.plus _ _ _ _ q22 _ q60) q62 :);
                                        (Tropic.Mag.finish _ _ q63 :)
                                      exact Classical.byContradiction q64)
  have h : 1 ≤ hlog horizonH ∧ hlog horizonH ≤ 2 * (N0 : ℝˢ)^5 := by
    have m : horizonH ≤ hexp logHorizonCore * 2 := by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 := fixed ℝ
                                                       let q3 := hexp logHorizonCore
                                                       have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q6 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q5 }
                                                       let q7 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                       have q8 := @Cash.Proof.cLeaf (Obj.El q2) q6 q7 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                       have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul _ _ q3 _ _ _ _ (@Cash.Proof.normAtom _ _ q3) (@Cash.Proof.normNat _ _ 2) (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _
                                                         (@Cash.Proof.epsR _ _ _) rfl)) q8
                                                       have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 horizonH) q9 (@Cash.Proof.aj _ _ _ _)
                                                       have q12 := @Cash.Proof.cLeaf (Obj.El q2) q6 (Cash.Proof.pre horizonH 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 horizonH) q12
                                                       have q14 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 q3) (@Cash.Proof.normOne (Obj.El q2) q6) (@Cash.Proof.ajs _ _ _ _)
                                                       let q15 : (Obj.El q2) := Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps
                                                       let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre horizonH 1 Cash.Proof.eps)
                                                       let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                       have q18 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.node q15 q16) q17
                                                       have q19 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q6 q15 q16) q18
                                                       have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q14 q13 q19) (And.right horizonH_bounds)
                                                       have q22 := @Cash.L.linkOne (Obj.El q2) q6 Cash.L.HRules.hyperLaw
                                                       have q23 := @Cash.Proof.cLeaf (Obj.El q2) q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q24 := @Cash.Proof.left0 (Obj.El q2) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q17 q15 Cash.Proof.z q17 q23 (@Cash.Proof.azl (Obj.El q2) q6 q17)
                                                       have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q6) (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
                                                       have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 q3) q25 (@Cash.Proof.azr (Obj.El q2) q6 q17)
                                                       have q27 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q26 (And.left (Cash.L.HRules.exp logHorizonCore))
                                                       let q29 := Cash.Proof.pre (hlog q3) 1 Cash.Proof.eps
                                                       let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
                                                       have q31 := @Cash.L.linkAtom (Obj.El q2) q6 Cash.L.HRules.hyperLaw q30
                                                       let q33 := Cash.Proof.pre logHorizonCore 1 Cash.Proof.eps
                                                       let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
                                                       have q35 := @Cash.L.linkAtom (Obj.El q2) q6 Cash.L.HRules.hyperLaw q34
                                                       have q36 := Cash.Proof.left0 _ _ _ _ _ q23 (@Cash.Proof.azl (Obj.El q2) q6 q34)
                                                       have q37 := Cash.L.packD _ _ (@Cash.Proof.hpos (Obj.El q2) q6 (⟨1, 0, 0⟩) rfl)
                                                       have q38 := @Cash.Proof.normAtom (Obj.El q2) q6 logHorizonCore
                                                       have q39 := @Cash.Proof.cLeaf (Obj.El q2) q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q40 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne (Obj.El q2) q6) q39
                                                       have q41 := @Cash.Proof.ajs (Obj.El q2) q6 q34 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                       have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q38 q40 q41) (And.left core)
                                                       have q43 := @Cash.Proof.cLeaf (Obj.El q2) q6 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q44 := Cash.Proof.both _ _ _ _ _ _ _ q23 q43 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
                                                       have q45 := @Cash.Proof.cLeaf (Obj.El q2) q6 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q46 := Cash.Proof.both _ _ _ _ _ _ _ q39 q45 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
                                                       have q47 := Cash.L.negD _ _ 6 q46 (Cash.L.negD _ _ 5 q44 (Cash.L.packD _ _ q42))
                                                       have q49 := fun (q32 : Cash.L.D q34 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q35 q22 q36 (@Cash.Proof.azr _ _ _) _ 1 5 _ q32 q37 q47 (@Cash.L.topD _ _ _) rfl
                                                       have q50 := @Cash.Proof.cLeaf (Obj.El q2) q6 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q51 := @Cash.Proof.normNeg (Obj.El q2) _ (hlog q3) q30 (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) (@Cash.Proof.normAtom (Obj.El q2) q6 (hlog q3)) q50
                                                       have q52 := @Cash.Proof.aj (Obj.El q2) q6 q34 (Cash.Proof.leaf ⟨0, 1, 0⟩ q29)
                                                       have q53 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q38 q51 q52) (And.right (Cash.L.HRules.exp logHorizonCore))
                                                       have q54 := @Cash.Proof.cLeaf (Obj.El q2) q6 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q55 := @Cash.Proof.both (Obj.El q2) _ q34 (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) (Cash.Proof.leaf ⟨0, 1, 0⟩ q33) q30 Cash.Proof.z Cash.Proof.z Cash.Proof.z q43 q54 (@Cash.Proof.azl
                                                         (Obj.El q2) q6 Cash.Proof.z)
                                                       have q56 := @Cash.Proof.left0 (Obj.El q2) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q33) q30 q34 Cash.Proof.z q30 q45 (@Cash.Proof.azl (Obj.El q2) q6 q30)
                                                       let q57 := Cash.Proof.pre (Cash.L.Lg q34) 1 Cash.Proof.eps
                                                       have q58 := @Cash.Proof.cLeaf (Obj.El q2) q6 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       let q59 := Cash.Proof.pre (Cash.L.Lg q30) 1 Cash.Proof.eps
                                                       have q60 := @Cash.Proof.azl (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q59)
                                                       have q61 := @Cash.Proof.cLeaf (Obj.El q2) q6 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q62 := @Cash.Proof.cLeaf (Obj.El q2) q6 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q63 := @Cash.Proof.both (Obj.El q2) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q57) (Cash.Proof.leaf ⟨0, 1, 0⟩ q59) (Cash.Proof.leaf ⟨0, 1, 0⟩ q57) (Cash.Proof.leaf
                                                         ⟨1, 0, 0⟩ q59) Cash.Proof.z Cash.Proof.z Cash.Proof.z q61 q62 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
                                                       have q64 := @Cash.L.topD (Obj.El q2) q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q57) (Cash.Proof.leaf ⟨0, 1, 0⟩ q59))
                                                       have q66 := fun (q28 : Cash.L.D q30 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q31 q35 q56 (Cash.Proof.left0 _ _ _ _ _ q58 q60) _ _ 4 7 q28 (Cash.L.refute _ _ q49)
                                                         (Cash.L.negD _ _ 4 q55 (Cash.L.packD _ _ q53)) (Cash.L.negD _ _ _ q63 q64) (@Eq.refl Bool true)
                                                       have q67 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 q3) (@Cash.Proof.normAtom (Obj.El q2) q6 (hlog q3))
                                                       have q68 := @Cash.Proof.cLeaf (Obj.El q2) q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q69 := Cash.Proof.both _ _ _ _ _ _ _ q39 q68 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
                                                       have q71 := fun (q21 : Cash.L.D (Cash.Proof.node q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q67 q22 q24 (@Cash.Proof.azr (Obj.El q2) q6 q30) 1 _ 6 _
                                                         (Cash.L.packD _ _ q27) (@Cash.L.topD (Obj.El q2) q6 q15) (Cash.L.negD _ _ _ q69 q21) (Cash.L.refute _ _ q66) (@Eq.refl Bool true)
                                                       have q72 := @Cash.L.unpackD (Obj.El q2) q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q17) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q69 (Cash.L.refute _ _ q71))
                                                       have q73 := Cash.Proof.left0 _ _ _ _ _ q39 (@Cash.Proof.azl (Obj.El q2) q6 q16)
                                                       have q74 := @Cash.Proof.aLeaf (Obj.El q2) q6 q7 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                       have q75 := Cash.Proof.both _ _ _ _ _ _ _ q73 q74 (@Cash.Proof.aj _ _ q16 _)
                                                       have q76 := Cash.Proof.hadd _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q20)) q72 q75
                                                       have q78 := fun (q1 : ¬horizonH ≤ q3 * 2) => have q11 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q10 (Cash.Proof.negLE _ _ _ q1) :);
                                                         have q77 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q11)) q76 (@Cash.Proof.both _ _ _ _ q16 _ _ _ _ q12 (@Cash.Proof.cLeaf _ _ q7 _ _
                                                         (@Eq.refl Bool true)) (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q77 :)
                                                       exact Classical.byContradiction q78)
    constructor <;> (first
                     | (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q3 : (Cash.Proof.Setup (Obj.El (fixed ℝ))) := { f := instFieldHy, o := instLinearOrderHy, h := q2 }
                        have q4 := @Cash.Proof.normAtom (Obj.El (fixed ℝ)) q3 (hlog horizonH)
                        have q5 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre (hlog horizonH) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q6 := @Cash.Proof.aj (Obj.El (fixed ℝ)) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog horizonH) 1 Cash.Proof.eps))
                        have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Obj.El (fixed ℝ)) q3) (Cash.Proof.normNeg _ _ _ q4 q5) q6
                        have q9 := @Cash.Proof.normAtom (Obj.El (fixed ℝ)) q3 logHorizonCore
                        have q10 := @Cash.Proof.normAtom (Obj.El (fixed ℝ)) q3 (hlog (hexp logHorizonCore))
                        have q11 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre (hlog (hexp logHorizonCore)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q12 := @Cash.Proof.ajs (Obj.El (fixed ℝ)) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre logHorizonCore 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog
                          (hexp logHorizonCore)) 1 Cash.Proof.eps))
                        have q13 := Cash.Proof.normSub _ _ _ _ _ q9 (Cash.Proof.normNeg _ _ _ q10 q11) q12
                        have q14 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q13 (And.right (Cash.L.HRules.exp logHorizonCore))
                        have q15 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre logHorizonCore 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q16 := @Cash.Proof.azl (Obj.El (fixed ℝ)) q3 Cash.Proof.z
                        have q17 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre (hlog (hexp logHorizonCore)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q18 := Cash.L.negD _ _ 4 (Cash.Proof.both _ _ _ _ _ _ _ q17 q15 q16) (Cash.L.packD _ _ q14)
                        let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (hlog (hexp logHorizonCore)) 1 Cash.Proof.eps)
                        have q20 := @Cash.L.unpackD (Obj.El (fixed ℝ)) q3 (Cash.Proof.node q19 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre logHorizonCore 1 Cash.Proof.eps))) Cash.Proof.Kind.eq q18
                        have q21 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne (Obj.El (fixed ℝ)) q3) q21
                        have q23 := Cash.Proof.normSub _ _ _ _ _ q9 q22 (@Cash.Proof.ajs _ _ _ _)
                        have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 (And.left core)
                        have q25 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q26 := Cash.L.negD _ _ 5 (Cash.Proof.both _ _ _ _ _ _ _ q25 q15 q16) (Cash.L.packD _ _ q24)
                        have q27 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre logHorizonCore 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q28 := Cash.L.negD _ _ 6 (Cash.Proof.both _ _ _ _ _ _ _ q21 q27 q16) q26
                        have q29 := @Cash.L.unpackD (Obj.El (fixed ℝ)) q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre logHorizonCore 1 Cash.Proof.eps))) Cash.Proof.Kind.ge q28
                        have q30 := Cash.Proof.hadd _ _ _ _ _ q20 q29 (@Cash.Proof.right1 _ _ _ _ _ q19 _ (@Cash.Proof.left1 _ _ q19 _ _ _ q19 q27 (@Cash.Proof.azr _ _ q19)) (@Cash.Proof.aj _ _ _ q19))
                        have q32 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) q16) (@Cash.Proof.azr _ _ _))
                          (And.left (Cash.L.HRules.exp logHorizonCore))
                        have q33 := @Cash.L.topD (Obj.El (fixed ℝ)) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre horizonH 1 Cash.Proof.eps))
                        have q34 := @Cash.Proof.normAtom (Obj.El (fixed ℝ)) q3 horizonH
                        have q35 := @Cash.Proof.normAtom (Obj.El (fixed ℝ)) q3 (hexp logHorizonCore)
                        have q36 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre (hexp logHorizonCore) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q37 := @Cash.Proof.ajs (Obj.El (fixed ℝ)) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre horizonH 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hexp logHorizonCore) 1 Cash.Proof.eps))
                        have q38 := Cash.Proof.normSub _ _ _ _ _ q34 (Cash.Proof.normNeg _ _ _ q35 q36) q37
                        have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 (And.left horizonH_bounds)
                        have q40 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre (hexp logHorizonCore) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q41 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre horizonH 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q42 := Cash.L.negD _ _ 5 (Cash.Proof.both _ _ _ _ _ _ _ q40 q41 q16) (Cash.L.packD _ _ q39)
                        have q44 := fun (q31 : Cash.L.D (Cash.Proof.node q19 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog horizonH) 1 Cash.Proof.eps))) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven _ _ _ _ _ q19
                          (@Cash.Proof.normAtom _ _ _) q10) (@Cash.L.linkGiven _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) q4) (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _))
                          (@Cash.Proof.left1 _ _ q19 _ _ _ q19 (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ q19)) 1 _ 6 _ (Cash.L.packD _ _ q32) q33 q42 q31 rfl
                        have q45 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q3 (Cash.Proof.pre (hlog horizonH) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q46 := Cash.L.negD _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q11 q45 q16) (Cash.L.refute _ _ q44)
                        have q47 := @Cash.L.unpackD (Obj.El (fixed ℝ)) q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog (hexp logHorizonCore)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                          (hlog horizonH) 1 Cash.Proof.eps))) Cash.Proof.Kind.ge q46
                        have q48 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q30 q47 (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ q19 _ _ _ q11 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _))
                        have q50 := fun (q1 : ¬1 ≤ hlog horizonH) => have q8 := (@Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ q7 (Cash.Proof.negLE _ _ _ q1) :); have q49 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _
                          (Cash.L.unpackD _ _ (Cash.L.packD _ _ q8)) q48 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q21 q45 q16) :); (Cash.Proof.hfalse q49 :)
                        exact Classical.byContradiction q50)
                     | (set_option backward.isDefEq.respectTransparency false in
                        let q2 := fixed ℝ
                        have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q4 : (Hy ℝ) := hnatCast N0
                        have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q7 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q6 }
                        let q8 := Cash.Proof.pre (hlog horizonH) 1 Cash.Proof.eps
                        let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                        let q10 := hexp logHorizonCore
                        let q11 := Cash.Proof.pre q10 1 Cash.Proof.eps
                        let q12 := Cash.Proof.leaf ⟨2, 0, 0⟩ q11
                        let q13 := Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps
                        let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                        have q15 := @Cash.L.linkAtom (Obj.El q2) q7 Cash.L.HRules.hyperLaw q12
                        have q16 := @Cash.Proof.normAtom (Obj.El q2) q7 (hlog horizonH)
                        have q17 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 horizonH) q16
                        let q18 := Cash.Proof.pre horizonH 1 Cash.Proof.eps
                        have q19 := @Cash.Proof.cLeaf (Obj.El q2) q7 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q20 := @Cash.Proof.left1 (Obj.El q2) _ q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q18) (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) Cash.Proof.z q12 q19 (@Cash.Proof.azr (Obj.El q2) q7 q12)
                        have q22 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ q10 _ _ _ _ (@Cash.Proof.normAtom _ _ q10) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _))
                          (@Cash.Proof.azr _ _ _)) (And.left (Cash.L.HRules.exp logHorizonCore))
                        have q23 := @Cash.Proof.cLeaf (Obj.El q2) q7 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q10) q23
                        have q25 := @Cash.Proof.ajs (Obj.El q2) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
                        have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 horizonH) q24 q25
                        have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q26 (And.left horizonH_bounds)
                        have q28 := @Cash.Proof.cLeaf (Obj.El q2) q7 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q29 := @Cash.Proof.cLeaf (Obj.El q2) q7 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q30 := Cash.Proof.both _ _ _ _ _ _ _ q28 q29 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                        have q31 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q10) (@Cash.Proof.normAtom (Obj.El q2) q7 (hlog q10))
                        have q32 := @Cash.Proof.azr (Obj.El q2) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
                        have q33 := @Cash.Proof.cLeaf (Obj.El q2) q7 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        let q34 := Cash.Proof.pre (hlog q10) 1 Cash.Proof.eps
                        let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
                        have q36 := Cash.Proof.left1 _ _ _ _ _ q33 (@Cash.Proof.azr (Obj.El q2) q7 q35)
                        have q37 := @Cash.L.topD (Obj.El q2) q7 (Cash.Proof.node q35 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8))
                        have q39 := fun (q21 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q31 q17 (Cash.Proof.left1 _ _ _ _ _ q19 q32) q36 1 _ 6 _ (Cash.L.packD _ _ q22) q21 (Cash.L.negD _ _ 5 q30
                          (Cash.L.packD _ _ q27)) q37 (@Eq.refl Bool true)
                        have q40 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 horizonH) q29
                        have q41 := @Cash.Proof.aj (Obj.El q2) q7 q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q18)
                        have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q11) rfl
                        have q43 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q10) (@Cash.Proof.normNat (Obj.El q2) q7 2) q42
                        have q44 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q43 q40 q41) m
                        have q45 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q11) rfl
                        have q46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q18) rfl
                        have q47 := Cash.Proof.mulL _ _ _ _ _ _ q45 q46 (@Cash.Proof.aj _ _ _ _)
                        have q48 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos (Obj.El q2) q7 (⟨1, 0, 1⟩) rfl) q47 (Cash.L.packD _ _ q44)
                        have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q18) rfl
                        have q50 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos (Obj.El q2) q7 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q42 q49 q41) q48
                        let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                        have q52 := Cash.Proof.left0 _ _ _ _ _ q33 (@Cash.Proof.azl (Obj.El q2) q7 q51)
                        have q53 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos (Obj.El q2) q7 (⟨2, 0, 0⟩) rfl) q42 (@Cash.L.topD _ _ _)
                        have q54 := @Cash.Proof.cLeaf (Obj.El q2) q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q55 := @Cash.Proof.cLeaf (Obj.El q2) q7 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q56 := Cash.Proof.both _ _ _ _ _ _ _ q54 q55 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                        have q58 := fun (q5 : Cash.L.D (Cash.Proof.node q9 q14) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q15 q17 q20 q52 _ _ _ 2 q53 (Cash.L.refute _ _ q39) q50 (Cash.L.negD _ _ _ q56 q5) (@Eq.refl Bool true)
                        have q59 := @Cash.L.unpackD (Obj.El q2) q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q51) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q56 (Cash.L.refute _ _ q58))
                        have q60 := @Cash.Proof.hpos (Obj.El q2) q7 (⟨100000000, 0, 69314718⟩) rfl
                        have q61 := @Cash.L.linkAtom (Obj.El q2) q7 Cash.L.HRules.hyperLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                        let q62 : (Obj.El q2) := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps
                        have q63 := @Cash.Proof.cLeaf (Obj.El q2) q7 q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q64 := @Cash.Proof.azr (Obj.El q2) q7 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                        have q65 := Cash.L.log2Upper _ _ q61 (Cash.Proof.left1 _ _ _ _ _ q63 q64)
                        have q66 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps) rfl
                        have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q62) rfl
                        have q68 := Cash.Proof.mulL _ _ _ _ _ _ q66 q67 (@Cash.Proof.aj _ _ _ _)
                        have q69 := Cash.L.posScaleD _ _ _ 1 q60 q68 (Cash.L.packD _ _ q65)
                        have q70 := @Cash.L.unpackD (Obj.El q2) q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ q62)) Cash.Proof.Kind.gt q69
                        have q71 := @Cash.Proof.hpos (Obj.El q2) q7 (⟨1063470849632879, 0, 49999999⟩) rfl
                        have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1063470849632879, 0, 49999999⟩) (⟨1063470849632879, 0, 49999999⟩) (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps) rfl
                        have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1063470849632879, 0, 49999999⟩) (⟨0, 30685282, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q62) rfl
                        have q74 := Cash.Proof.mulL _ _ _ _ _ _ q72 q73 (@Cash.Proof.aj _ _ _ _)
                        have q75 := @Cash.Proof.normAtom (Obj.El q2) q7 logHorizonCore
                        have q76 := @Cash.Proof.cLeaf (Obj.El q2) q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q77 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne (Obj.El q2) q7) q76
                        have q78 := Cash.Proof.normSub _ _ _ _ _ q75 q77 (@Cash.Proof.ajs _ _ _ _)
                        have q79 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q78 (And.left core)
                        have q80 := @Cash.Proof.cLeaf (Obj.El q2) q7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        let q81 := Cash.Proof.pre logHorizonCore 1 Cash.Proof.eps
                        have q82 := @Cash.Proof.cLeaf (Obj.El q2) q7 q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q83 := Cash.Proof.both _ _ _ _ _ _ _ q80 q82 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                        have q84 := @Cash.Proof.cLeaf (Obj.El q2) q7 q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q85 := Cash.Proof.both _ _ _ _ _ _ _ q76 q84 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                        have q86 := Cash.L.negD _ _ 6 q85 (Cash.L.negD _ _ 5 q83 (Cash.L.packD _ _ q79))
                        let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q81
                        have q88 := @Cash.L.unpackD (Obj.El q2) q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q87) Cash.Proof.Kind.ge q86
                        have q89 := @Cash.Proof.aLeaf (Obj.El q2) q7 Cash.Proof.eps (⟨1063470849632879, 0, 49999999⟩) (⟨0, 1, 0⟩) (⟨1063470799632879, 0, 49999999⟩) rfl
                        let q90 : (Obj.El q2) := Cash.Proof.leaf ⟨1063470799632879, 0, 49999999⟩ Cash.Proof.eps
                        have q91 := @Cash.Proof.right0 (Obj.El q2) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q87 (Cash.Proof.leaf ⟨1063470849632879, 0, 49999999⟩ Cash.Proof.eps) q90 (Cash.Proof.node q90 q87) q89 (@Cash.Proof.aj
                          (Obj.El q2) q7 q90 q87)
                        let q92 := Cash.Proof.leaf ⟨0, 30685282, 0⟩ q62
                        have q93 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q90 q87) q92
                        have q94 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q70 q71 q74) q88 (Cash.Proof.left0 _ _ _ _ _ q91 q93)
                        have q95 := @Cash.Proof.cLeaf (Obj.El q2) q7 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        let q96 := Cash.Proof.leaf ⟨0, 1, 0⟩ q34
                        have q97 := @Cash.Proof.normNeg (Obj.El q2) _ (hlog q10) q35 q96 (@Cash.Proof.normAtom (Obj.El q2) q7 (hlog q10)) q95
                        have q98 := Cash.Proof.normSub _ _ _ _ _ q75 q97 (@Cash.Proof.aj (Obj.El q2) q7 q87 q96)
                        have q99 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q98 (And.right (Cash.L.HRules.exp logHorizonCore))
                        have q100 := Cash.Proof.preB q4 _ _ _ 2 2 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
                        have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 rfl
                        have q102 := Cash.Proof.preB q4 _ _ _ 1 1 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
                        have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q102 rfl
                        have q104 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ q4 _ (@Cash.Proof.normAtom _ _ q4)) q103
                        have q105 := Cash.Proof.preB q4 _ _ _ 4 1 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
                        have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 rfl
                        have q107 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q104 q101) (@Cash.Proof.normAtom (Obj.El q2) q7 q4) q106
                        have q108 := Cash.Proof.normSub _ _ _ _ _ q107 (@Cash.Proof.normNeg _ _ _ q87 _ q75 q82) (@Cash.Proof.ajs _ _ _ _)
                        have q109 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q108 (And.right core)
                        let q110 := Cash.Proof.pre q4 5 Cash.Proof.eps
                        have q111 := @Cash.Proof.cLeaf (Obj.El q2) q7 q110 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q112 := Cash.Proof.both _ _ _ _ _ _ _ q84 q111 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                        have q113 := @Cash.Proof.cLeaf (Obj.El q2) q7 q110 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q114 := Cash.Proof.both _ _ _ _ _ _ _ q82 q113 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                        have q115 := Cash.L.negD _ _ 6 q114 (Cash.L.negD _ _ 5 q112 (Cash.L.packD _ _ q109))
                        let q116 := Cash.Proof.leaf ⟨0, 1, 0⟩ q81
                        have q117 := @Cash.L.unpackD (Obj.El q2) q7 (Cash.Proof.node q116 (Cash.Proof.leaf ⟨1, 0, 0⟩ q110)) Cash.Proof.Kind.ge q115
                        have q118 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q81) rfl
                        have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q110) rfl
                        have q120 := Cash.Proof.mulL _ _ _ _ _ _ q118 q119 (@Cash.Proof.aj _ _ _ _)
                        have q121 := Cash.Proof.hmul _ _ _ _ _ q117 (@Cash.Proof.hpos (Obj.El q2) q7 (⟨2, 0, 0⟩) rfl) q120
                        have q122 := @Cash.Proof.aLeaf (Obj.El q2) q7 q81 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q123 := @Cash.Proof.left0 (Obj.El q2) _ q87 q96 (Cash.Proof.leaf ⟨0, 2, 0⟩ q81) q116 (Cash.Proof.node q116 q96) q122 (@Cash.Proof.aj (Obj.El q2) q7 q116 q96)
                        let q124 := Cash.Proof.leaf ⟨2, 0, 0⟩ q110
                        have q125 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q116 q96) q124
                        have q126 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q99)) q121 (Cash.Proof.right0 _ _ _ _ _ q123 q125)
                        have q127 := Cash.Proof.left1 _ _ _ _ _ q82 (@Cash.Proof.azr (Obj.El q2) q7 q90)
                        have q128 := @Cash.Proof.right0 (Obj.El q2) _ q116 q96 (Cash.Proof.node q90 q87) q90 (Cash.Proof.node q90 q96) q127 (@Cash.Proof.aj (Obj.El q2) q7 q90 q96)
                        have q129 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q90 q96) (Cash.Proof.node q124 q92)
                        have q130 := Cash.Proof.both _ _ _ _ _ _ _ q128 (@Cash.Proof.ajs (Obj.El q2) q7 q92 q124) q129
                        have q131 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q94 q126 q130
                        have q132 := @Cash.Proof.cLeaf (Obj.El q2) q7 q110 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                        have q133 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q7 q110) rfl
                        have q134 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Obj.El q2) q7 2) q107 q133
                        have q135 := Cash.Proof.normSub _ _ _ _ _ q16 (Cash.Proof.normNeg _ _ _ q134 q132) (@Cash.Proof.aj _ _ q9 _)
                        let q138 := Cash.Proof.leaf ⟨1, 0, 0⟩ q62
                        let q139 := Cash.Proof.node q35 (Cash.Proof.node q14 q138)
                        have q140 := @Cash.Proof.cLeaf (Obj.El q2) q7 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q141 := @Cash.Proof.left1 (Obj.El q2) _ q51 (Cash.Proof.leaf ⟨0, 1, 0⟩ q62) q138 Cash.Proof.z q51 q63 (@Cash.Proof.azr (Obj.El q2) q7 q51)
                        have q142 := Cash.Proof.both _ _ _ _ _ _ _ q140 q141 (@Cash.Proof.azl (Obj.El q2) q7 q51)
                        have q143 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q31 q61 q15 q42 (@Cash.Proof.aj (Obj.El q2) q7 q35 q138) q142
                        have q144 := @Cash.Proof.cLeaf (Obj.El q2) q7 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q145 := Cash.Proof.both _ _ _ _ _ _ _ q55 q144 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                        have q146 := Cash.Proof.both _ _ _ _ _ _ _ q95 q145 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                        have q148 := fun (q137 : Cash.L.D q139 3) => Cash.L.orClash _ _ _ _ q143 (@Cash.L.posScaleD _ _ _ q12 _ 3 (@Cash.Proof.hpos (Obj.El q2) q7 (⟨2, 0, 0⟩) rfl) q42 (@Cash.L.weaken _ _ _ 1 3 (@Eq.refl Bool true)
                          (Cash.L.packD _ _ q22))) (Cash.L.negD _ _ _ q146 q137)
                        have q149 := @Cash.L.unpackD (Obj.El q2) q7 q139 Cash.Proof.Kind.eq (Cash.L.refute _ _ q148)
                        have q151 := @Cash.Proof.hpos (Obj.El q2) q7 (⟨50000000, 0, 34657358⟩) rfl
                        have q152 := @Cash.Proof.cLeaf (Obj.El q2) q7 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                        have q153 := @Cash.Proof.left0 (Obj.El q2) _ (Cash.Proof.leaf ⟨0, 34657359, 49999999⟩ Cash.Proof.eps) q138 (Cash.Proof.leaf ⟨34657359, 0, 49999999⟩ Cash.Proof.eps) Cash.Proof.z q138 q152 (@Cash.Proof.azl
                          (Obj.El q2) q7 q138)
                        have q154 := @Cash.L.log2Lower (Obj.El q2) _ _ q138 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 34657359, 49999999⟩ Cash.Proof.eps) q138) q61 q153
                        have q155 := Cash.Proof.both _ _ _ _ _ _ _ q152 q144 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                        have q156 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps) rfl
                        have q157 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q62) rfl
                        have q158 := Cash.Proof.mulL _ _ _ _ _ _ q156 q157 (@Cash.Proof.aj _ _ _ _)
                        have q159 := Cash.L.posScaleD _ _ _ 2 q151 q158 (Cash.L.negD _ _ 1 q155 (Cash.L.packD _ _ q154))
                        have q160 := @Cash.Proof.cLeaf (Obj.El q2) q7 q62 (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                        have q161 := Cash.Proof.both _ _ _ _ _ _ _ q76 q160 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                        have q162 := @Cash.L.unpackD (Obj.El q2) q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ q62)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q161 q159)
                        have q163 := @Cash.Proof.hpos (Obj.El q2) q7 (⟨1063470799632879, 0, 49999999⟩) rfl
                        have q164 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1063470799632879, 0, 49999999⟩) (⟨0, 1063470799632879, 49999999⟩) (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps) rfl
                        have q165 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1063470799632879, 0, 49999999⟩) (⟨30685281, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q62) rfl
                        have q166 := Cash.Proof.mulL _ _ _ _ _ _ q164 q165 (@Cash.Proof.aj _ _ _ _)
                        let q167 := Cash.Proof.node q35 q9
                        have q168 := @Cash.Proof.ajs (Obj.El q2) q7 q167 (Cash.Proof.leaf ⟨0, 1063470799632879, 49999999⟩ Cash.Proof.eps)
                        have q169 := @Cash.Proof.aLeaf (Obj.El q2) q7 q62 (⟨1, 0, 0⟩) (⟨30685281, 0, 0⟩) (⟨30685282, 0, 0⟩) rfl
                        let q170 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q110) q14
                        let q171 := Cash.Proof.leaf ⟨30685282, 0, 0⟩ q62
                        have q172 := Cash.Proof.left1 _ _ _ _ _ q169 (@Cash.Proof.aj (Obj.El q2) q7 q170 q171)
                        have q173 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1063470799632879, 49999999⟩ Cash.Proof.eps) q167) (Cash.Proof.node q170 q171)
                        have q175 := @Cash.Proof.cLeaf (Obj.El q2) q7 Cash.Proof.eps (⟨1063470799632879, 0, 49999999⟩) (⟨0, 1063470799632879, 49999999⟩) rfl
                        have q176 := @Cash.Proof.right0 (Obj.El q2) _ q35 q9 q96 Cash.Proof.z q9 q140 (@Cash.Proof.azl (Obj.El q2) q7 q9)
                        have q177 := @Cash.Proof.both (Obj.El q2) _ q90 q96 (Cash.Proof.leaf ⟨0, 1063470799632879, 49999999⟩ Cash.Proof.eps) q167 Cash.Proof.z q9 q9 q175 q176 (@Cash.Proof.azl (Obj.El q2) q7 q9)
                        have q178 := @Cash.Proof.cLeaf (Obj.El q2) q7 q62 (⟨0, 30685282, 0⟩) (⟨30685282, 0, 0⟩) rfl
                        have q179 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.right0 _ _ _ q14 q124 _ q14 q132 (@Cash.Proof.azl _ _ q14)) q178 (@Cash.Proof.azr (Obj.El q2) q7 q14)
                        have q180 := @Cash.Proof.both (Obj.El q2) _ (Cash.Proof.node q90 q96) (Cash.Proof.node q124 q92) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1063470799632879, 49999999⟩ Cash.Proof.eps) q167)
                          (Cash.Proof.node q170 q171) q9 q14 (Cash.Proof.node q9 q14) q177 q179 (@Cash.Proof.aj (Obj.El q2) q7 q9 q14)
                        have q183 := fun (q1 : (¬hlog horizonH ≤ 2 * q4 ^ 5 :)) => have q136 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q135 (@Cash.Proof.negLE _ _ _ _ q1) :); have q150 := (Cash.Proof.hadd _ _ _ _ _ (Cash.L.unpackD _ _
                          (Cash.L.packD _ _ q136)) q149 (@Cash.Proof.both _ _ q9 _ q35 _ _ _ _ (@Cash.Proof.ajs _ _ q9 q35) (@Cash.Proof.right0 _ _ q14 q138 _ _ _ (@Cash.Proof.aj _ _ _ q14) (@Cash.Proof.aj _ _ _ q138))
                          (@Cash.Proof.aj _ _ _ _)) :); have q174 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q150 (Cash.Proof.hmul _ _ _ _ _ q162 q163 q166) (Cash.Proof.both _ _ _ _ _ _ _ q168 q172 q173) :);
                          have q181 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q131 q174 q180 :); have q182 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q59 q181 (@Cash.Proof.both _ _ _ q51 q9 q14 _ _ _ q33
                          (@Cash.Proof.cLeaf _ _ q13 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q182 :)
                        exact Classical.byContradiction q183))
  have h' : hexp (17/16 * hlog (hlog horizonH)) ≤ (N0 : ℝˢ)^6 / 2 := by (set_option backward.isDefEq.respectTransparency false in
                                                                         let q2 := fixed ℝ
                                                                         have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 15)
                                                                         have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
                                                                         let q5 := 17 / 16 * hlog (hlog horizonH)
                                                                         let q6 := hexp q5
                                                                         let q7 : (Hy ℝ) := hnatCast N0
                                                                         have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                         have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q11 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q10 }
                                                                         let q12 := Cash.Proof.pre q7 5 Cash.Proof.eps
                                                                         let q13 := Cash.Proof.leaf ⟨2, 0, 0⟩ q12
                                                                         let q14 := Cash.Proof.pre (Cash.L.Lg q13) 1 Cash.Proof.eps
                                                                         let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                                                                         let q16 := Cash.Proof.pre (hlog (hlog horizonH)) 1 Cash.Proof.eps
                                                                         let q17 := Cash.Proof.node q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
                                                                         have q18 := @Cash.L.linkAtom (Obj.El q2) q11 Cash.L.HRules.hyperLaw q13
                                                                         let q20 := Cash.Proof.pre (hlog horizonH) 1 Cash.Proof.eps
                                                                         have q21 := @Cash.L.linkOne (Obj.El q2) q11 Cash.L.HRules.hyperLaw
                                                                         have q22 := Cash.L.packD _ _ (@Cash.Proof.hpos (Obj.El q2) q11 (⟨1, 0, 0⟩) rfl)
                                                                         have q23 := @Cash.Proof.normAtom (Obj.El q2) q11 (hlog horizonH)
                                                                         have q24 := @Cash.Proof.cLeaf (Obj.El q2) q11 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne (Obj.El q2) q11) q24
                                                                         have q26 := Cash.Proof.normSub _ _ _ _ _ q23 q25 (@Cash.Proof.ajs _ _ _ _)
                                                                         have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q26 (And.left h)
                                                                         have q28 := @Cash.Proof.cLeaf (Obj.El q2) q11 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q29 := @Cash.Proof.cLeaf (Obj.El q2) q11 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q30 := Cash.Proof.both _ _ _ _ _ _ _ q28 q29 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                                                                         have q31 := @Cash.Proof.cLeaf (Obj.El q2) q11 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q32 := Cash.Proof.both _ _ _ _ _ _ _ q24 q31 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                                                                         have q33 := Cash.L.negD _ _ 6 q32 (Cash.L.negD _ _ 5 q30 (Cash.L.packD _ _ q27))
                                                                         have q35 := fun (q19 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _)
                                                                           (@Cash.Proof.normAtom _ _ _)) q21 (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _))
                                                                           (@Cash.Proof.azr _ _ _) _ 1 5 _ q19 q22 q33 (@Cash.L.topD _ _ _) rfl
                                                                         have q36 := Cash.Proof.preB q7 _ _ _ 1 1 (@Cash.Proof.epsL (Obj.El q2) q11 Cash.Proof.eps)
                                                                         have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                                                                         have q38 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ q7 _ (@Cash.Proof.normAtom _ _ q7)) q37
                                                                         have q39 := Cash.Proof.preB q7 _ _ _ 2 2 (@Cash.Proof.epsL (Obj.El q2) q11 Cash.Proof.eps)
                                                                         have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
                                                                         have q41 := Cash.Proof.preB q7 _ _ _ 4 1 (@Cash.Proof.epsL (Obj.El q2) q11 Cash.Proof.eps)
                                                                         have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
                                                                         have q43 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q38 q40) (@Cash.Proof.normAtom (Obj.El q2) q11 q7) q42
                                                                         have q44 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q11 q12) rfl
                                                                         have q45 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Obj.El q2) q11 2) q43 q44
                                                                         have q46 := Cash.Proof.normSub _ _ _ _ _ q45 (@Cash.Proof.normNeg _ _ _ _ _ q23 q29) (@Cash.Proof.ajs _ _ q13 _)
                                                                         have q47 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q46 (And.right h)
                                                                         have q48 := @Cash.Proof.cLeaf (Obj.El q2) q11 q12 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                         have q49 := Cash.Proof.both _ _ _ _ _ _ _ q31 q48 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                                                                         have q50 := @Cash.Proof.cLeaf (Obj.El q2) q11 q12 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                         have q51 := Cash.Proof.both _ _ _ _ _ _ _ q29 q50 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                                                                         have q52 := Cash.L.negD _ _ 6 q51 (Cash.L.negD _ _ 5 q49 (Cash.L.packD _ _ q47))
                                                                         have q53 := @Cash.Proof.normAtom (Obj.El q2) q11 (hlog (hlog horizonH))
                                                                         have q54 := @Cash.Proof.left0 (Obj.El q2) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q20) q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20) Cash.Proof.z q13 q31 (@Cash.Proof.azl
                                                                           (Obj.El q2) q11 q13)
                                                                         have q55 := @Cash.Proof.cLeaf (Obj.El q2) q11 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
                                                                         have q57 := @Cash.Proof.left1 (Obj.El q2) _ q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16) q56 Cash.Proof.z q15 q55 (@Cash.Proof.azr (Obj.El q2) q11 q15)
                                                                         have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q12) rfl
                                                                         have q59 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos (Obj.El q2) q11 (⟨2, 0, 0⟩) rfl) q58 (@Cash.L.topD _ _ _)
                                                                         have q61 := fun (q9 : Cash.L.D q17 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q18 (Cash.L.linkGiven _ _ _ q23 q53) q54 q57 _ _ 5 _ q59 (Cash.L.refute _ _ q35) q52 q9
                                                                           (@Eq.refl Bool true)
                                                                         have q62 := @Cash.L.unpackD (Obj.El q2) q11 q17 Cash.Proof.Kind.ge (Cash.L.refute _ _ q61)
                                                                         have q63 := @Cash.Proof.hpos (Obj.El q2) q11 (⟨100000000, 0, 69314718⟩) rfl
                                                                         have q64 := @Cash.L.linkAtom (Obj.El q2) q11 Cash.L.HRules.hyperLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                         let q65 : (Obj.El q2) := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps
                                                                         have q66 := @Cash.Proof.cLeaf (Obj.El q2) q11 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q67 := @Cash.Proof.azr (Obj.El q2) q11 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                                         have q68 := Cash.L.log2Upper _ _ q64 (Cash.Proof.left1 _ _ _ _ _ q66 q67)
                                                                         have q69 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q11 Cash.Proof.eps) rfl
                                                                         have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q65) rfl
                                                                         have q71 := Cash.Proof.mulL _ _ _ _ _ _ q69 q70 (@Cash.Proof.aj _ _ _ _)
                                                                         have q72 := Cash.L.posScaleD _ _ _ 1 q63 q71 (Cash.L.packD _ _ q68)
                                                                         have q73 := @Cash.L.unpackD (Obj.El q2) q11 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                           ⟨0, 100000000, 69314718⟩ q65)) Cash.Proof.Kind.gt q72
                                                                         have q74 := @Cash.Proof.hpos (Obj.El q2) q11 (⟨7989494109307677262857, 0, 15178449999999⟩) rfl
                                                                         have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7989494109307677262857, 0, 15178449999999⟩) (⟨7989494109307677262857, 0, 15178449999999⟩) (@Cash.Proof.epsL
                                                                           (Obj.El q2) q11 Cash.Proof.eps) rfl
                                                                         have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨7989494109307677262857, 0, 15178449999999⟩) (⟨0, 230528067474606, 303568⟩) (@Cash.Proof.epsR
                                                                           (Obj.El q2) q11 q65) rfl
                                                                         have q77 := Cash.Proof.mulL _ _ _ _ _ _ q75 q76 (@Cash.Proof.aj _ _ _ _)
                                                                         let q79 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 4 Cash.Proof.eps)
                                                                         let q80 := Cash.Proof.pre (Cash.L.Lg q79) 1 Cash.Proof.eps
                                                                         let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ q80
                                                                         let q82 := Cash.Proof.pre q7 1 Cash.Proof.eps
                                                                         let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q82
                                                                         let q84 := Cash.Proof.pre (Cash.L.Lg q83) 1 Cash.Proof.eps
                                                                         let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ q84
                                                                         let q86 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                                                         let q87 := Cash.Proof.pre (Cash.L.Lg q86) 1 Cash.Proof.eps
                                                                         let q88 := Cash.Proof.node q81 (Cash.Proof.node q85 (Cash.Proof.leaf ⟨0, 1, 0⟩ q87))
                                                                         have q89 := @Cash.L.linkAtom (Obj.El q2) q11 Cash.L.HRules.hyperLaw q79
                                                                         have q90 := @Cash.L.linkAtom (Obj.El q2) q11 Cash.L.HRules.hyperLaw q83
                                                                         have q91 := @Cash.L.linkAtom (Obj.El q2) q11 Cash.L.HRules.hyperLaw q86
                                                                         have q92 := @Cash.Proof.cLeaf (Obj.El q2) q11 q80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q93 := @Cash.Proof.cLeaf (Obj.El q2) q11 q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         let q94 := Cash.Proof.leaf ⟨1, 0, 0⟩ q87
                                                                         have q95 := Cash.Proof.left0 _ _ _ _ _ q93 (@Cash.Proof.azl (Obj.El q2) q11 q94)
                                                                         have q96 := Cash.Proof.both _ _ _ _ _ _ _ q92 q95 (@Cash.Proof.azl (Obj.El q2) q11 q94)
                                                                         have q97 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q89 q90 q91 q42 (@Cash.Proof.aj (Obj.El q2) q11 q81 q85) q96
                                                                         let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 2 Cash.Proof.eps)
                                                                         have q103 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q11 Cash.Proof.eps) rfl
                                                                         have q104 := @Cash.Proof.aLeaf (Obj.El q2) q11 q65 (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                                                         have q105 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q11 Cash.Proof.eps) rfl
                                                                         have q106 := @Cash.Proof.aLeaf (Obj.El q2) q11 q65 (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                         have q107 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q11 Cash.Proof.eps) rfl
                                                                         have q108 := @Cash.Proof.aLeaf (Obj.El q2) q11 q65 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                         have q109 := Cash.L.assemble _ _ _ _ _ _ q64 q64 (@Cash.Proof.hpos (Obj.El q2) q11 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos (Obj.El q2) q11 (⟨2, 0, 0⟩) rfl) q107 q108
                                                                         have q110 := Cash.L.assemble _ _ _ _ _ _ q109 q64 (@Cash.Proof.hpos (Obj.El q2) q11 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos (Obj.El q2) q11 (⟨2, 0, 0⟩) rfl) q105 q106
                                                                         have q111 := Cash.L.assemble _ _ _ _ _ _ q110 q110 (@Cash.Proof.hpos (Obj.El q2) q11 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos (Obj.El q2) q11 (⟨8, 0, 0⟩) rfl) q103 q104
                                                                         have q112 := @Cash.L.linkAtom (Obj.El q2) q11 Cash.L.HRules.hyperLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                                                                         have q113 := @Cash.Proof.hpos (Obj.El q2) q11 (⟨64, 0, 0⟩) rfl
                                                                         have q114 := @Cash.Proof.hpos (Obj.El q2) q11 (⟨15625, 0, 0⟩) rfl
                                                                         have q115 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q11 Cash.Proof.eps) rfl
                                                                         have q116 := Cash.L.assemble _ _ _ _ _ _ q111 q112 q113 q114 q115 (@Cash.Proof.ajs _ _ _ _)
                                                                         have q117 := @Cash.Proof.cLeaf (Obj.El q2) q11 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                                                         have q118 := @Cash.Proof.left0 (Obj.El q2) _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q83 (Cash.Proof.leaf
                                                                           ⟨1000000, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q83 q117 (@Cash.Proof.azl (Obj.El q2) q11 q83)
                                                                         have q119 := @Cash.Proof.hpos (Obj.El q2) q11 (⟨1000000, 0, 0⟩) rfl
                                                                         have q120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q11 Cash.Proof.eps) rfl
                                                                         have q121 := @Cash.Proof.hpos (Obj.El q2) q11 (⟨1, 0, 999999⟩) rfl
                                                                         have q122 := @Cash.Proof.cLeaf (Obj.El q2) q11 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                                                         have q123 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat (Obj.El q2) q11 1000000) q122
                                                                         have q124 := @Cash.Proof.ajs (Obj.El q2) q11 q83 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
                                                                         have q125 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q11 q7) q123 q124
                                                                         have q126 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q125 n
                                                                         have q127 := @Cash.Proof.cLeaf (Obj.El q2) q11 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q128 := Cash.Proof.both _ _ _ _ _ _ _ q117 q127 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                                                                         have q129 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q11 Cash.Proof.eps) rfl
                                                                         have q130 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q82) rfl
                                                                         have q131 := Cash.Proof.mulL _ _ _ _ _ _ q129 q130 (@Cash.Proof.aj _ _ _ _)
                                                                         have q132 := Cash.L.posScaleD _ _ _ 6 q121 q131 (Cash.L.negD _ _ 5 q128 (Cash.L.packD _ _ q126))
                                                                         have q133 := @Cash.Proof.cLeaf (Obj.El q2) q11 q82 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                                                         have q134 := Cash.Proof.both _ _ _ _ _ _ _ q24 q133 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                                                                         have q135 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q11 Cash.Proof.eps) rfl
                                                                         have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q82) rfl
                                                                         have q137 := @Cash.Proof.aj (Obj.El q2) q11 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q83
                                                                         have q138 := Cash.L.posScaleD _ _ _ 5 q119 (Cash.Proof.mulL _ _ _ _ _ _ q135 q136 q137) (Cash.L.negD _ _ _ q134 q132)
                                                                         have q139 := @Cash.Proof.cLeaf (Obj.El q2) q11 q65 (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                                                         let q140 : (Obj.El q2) := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps
                                                                         have q141 := @Cash.Proof.cLeaf (Obj.El q2) q11 q140 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q142 := Cash.Proof.both _ _ _ _ _ _ _ q141 q139 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                                                                         have q143 := Cash.Proof.left1 _ _ _ _ _ q142 (@Cash.Proof.azr (Obj.El q2) q11 q85)
                                                                         let q144 := Cash.Proof.node q85 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q140) (Cash.Proof.leaf ⟨0, 6, 0⟩ q65))
                                                                         have q146 := fun (q102 : Cash.L.D q83 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q90 q116 q118 q143 _ _ _ _ q102 (Cash.L.posScaleD _ _ _ 1 q119 q120 q22) q138
                                                                           (@Cash.L.topD (Obj.El q2) q11 q144) (@Eq.refl Bool true)
                                                                         have q148 := fun (q100 : Cash.L.D q101 6) => Cash.L.Product.conflict _ _ _ q37 _ _ _ (Cash.L.refute _ _ q146) (Cash.L.refute _ _ q146) q100 rfl
                                                                         have q150 := fun (q99 : Cash.L.D q79 6) => Cash.L.Product.conflict _ _ _ q40 _ _ _ (Cash.L.refute _ _ q148) (Cash.L.refute _ _ q148) q99 rfl
                                                                         have q152 := fun (q98 : Cash.L.D q86 6) => Cash.L.Product.conflict _ _ _ q42 _ _ _ (Cash.L.refute _ _ q150) (Cash.L.refute _ _ q146) q98 rfl
                                                                         have q153 := @Cash.L.weaken (Obj.El q2) _ q86 1 3 rfl (Cash.L.refute _ _ q152)
                                                                         have q154 := @Cash.Proof.cLeaf (Obj.El q2) q11 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q155 := @Cash.Proof.cLeaf (Obj.El q2) q11 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q156 := @Cash.Proof.cLeaf (Obj.El q2) q11 q87 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q157 := @Cash.Proof.both (Obj.El q2) _ q85 (Cash.Proof.leaf ⟨0, 1, 0⟩ q87) (Cash.Proof.leaf ⟨0, 1, 0⟩ q84) q94 Cash.Proof.z Cash.Proof.z Cash.Proof.z q155 q156
                                                                           (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                                                                         have q158 := Cash.Proof.both _ _ _ _ _ _ _ q154 q157 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                                                                         have q160 := fun (q78 : Cash.L.D q88 3) => Cash.L.orClash _ _ _ _ q97 q153 (Cash.L.negD _ _ _ q158 q78)
                                                                         have q161 := @Cash.L.unpackD (Obj.El q2) q11 q88 Cash.Proof.Kind.eq (Cash.L.refute _ _ q160)
                                                                         have q162 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q73 q74 q77) q161 (@Cash.Proof.left0 _ _ _ _ q88 _ _
                                                                           (@Cash.Proof.right0 _ _ q81 _ _ _ _ (@Cash.Proof.aj _ _ _ q81) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ _))
                                                                         have q165 := fun (q163 : Cash.L.D q144 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q90 q116 q118 q143 _ _ _ _ (@Cash.L.topD (Obj.El q2) q11 q83)
                                                                           (Cash.L.posScaleD _ _ _ 1 q119 q120 q22) q138 q163 rfl
                                                                         have q166 := @Cash.L.unpackD (Obj.El q2) q11 q144 Cash.Proof.Kind.ge (Cash.L.refute _ _ q165)
                                                                         have q167 := @Cash.Proof.hpos (Obj.El q2) q11 (⟨11, 0, 16⟩) rfl
                                                                         have q168 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11, 0, 16⟩) (⟨11, 0, 16⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q84) (@Eq.refl Bool true)
                                                                         have q169 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨11, 0, 16⟩) (⟨0, 11, 16⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q140) (@Eq.refl Bool true)
                                                                         have q170 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨11, 0, 16⟩) (⟨0, 66, 16⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q65) rfl
                                                                         let q171 := Cash.Proof.leaf ⟨0, 11, 16⟩ q140
                                                                         let q172 := Cash.Proof.leaf ⟨0, 66, 16⟩ q65
                                                                         have q173 := Cash.Proof.mulL _ _ _ _ _ _ q169 q170 (@Cash.Proof.aj (Obj.El q2) q11 q171 q172)
                                                                         have q174 := @Cash.Proof.aj (Obj.El q2) q11 (Cash.Proof.leaf ⟨11, 0, 16⟩ q84) (Cash.Proof.node q171 q172)
                                                                         have q175 := Cash.Proof.hmul _ _ _ _ _ q166 q167 (Cash.Proof.mulL _ _ _ _ _ _ q168 q173 q174)
                                                                         let q177 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
                                                                         let q178 := Cash.Proof.leaf ⟨1, 0, 0⟩ q65
                                                                         let q179 := Cash.Proof.node q94 (Cash.Proof.node q177 q178)
                                                                         have q180 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos (Obj.El q2) q11 (⟨2, 0, 0⟩) rfl) q58 q153
                                                                         have q181 := @Cash.Proof.cLeaf (Obj.El q2) q11 q87 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q182 := @Cash.Proof.cLeaf (Obj.El q2) q11 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q183 := @Cash.Proof.cLeaf (Obj.El q2) q11 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q184 := Cash.Proof.both _ _ _ _ _ _ _ q182 q183 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                                                                         have q185 := Cash.Proof.both _ _ _ _ _ _ _ q181 q184 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                                                                         have q187 := fun (q176 : Cash.L.D q179 3) => Cash.L.orClash _ _ _ _ (@Cash.L.prodLinked _ _ _ _ q86 q13 q178 q94 q15 _ _ q64 q91 q18 q44 (@Cash.Proof.ajs _ _ q178 q94)
                                                                           (@Cash.Proof.both _ _ _ _ q94 q178 _ q15 q15 q156 (@Cash.Proof.left1 _ _ q15 _ q178 _ q15 q66 (@Cash.Proof.azr (Obj.El q2) q11 q15)) (@Cash.Proof.azl _ _ q15))) q180
                                                                           (Cash.L.negD _ _ _ q185 q176)
                                                                         have q188 := @Cash.L.unpackD (Obj.El q2) q11 q179 Cash.Proof.Kind.eq (Cash.L.refute _ _ q187)
                                                                         have q189 := @Cash.L.linkAtom (Obj.El q2) q11 Cash.L.HRules.hyperLaw q101
                                                                         have q190 := @Cash.Proof.aLeaf (Obj.El q2) q11 q84 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                         have q191 := @Cash.Proof.cLeaf (Obj.El q2) q11 q84 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                         let q192 := Cash.Proof.pre (Cash.L.Lg q101) 1 Cash.Proof.eps
                                                                         let q193 := Cash.Proof.leaf ⟨1, 0, 0⟩ q192
                                                                         have q194 := Cash.Proof.left0 _ _ _ _ _ q191 (@Cash.Proof.azl (Obj.El q2) q11 q193)
                                                                         have q195 := Cash.L.sqLinked _ _ _ _ _ _ q90 q189 q37 q190 q194
                                                                         have q196 := @Cash.Proof.cLeaf (Obj.El q2) q11 q192 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q197 := Cash.Proof.both _ _ _ _ _ _ _ q191 q196 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                                                                         have q198 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q84) rfl
                                                                         have q199 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q192) rfl
                                                                         let q200 := Cash.Proof.leaf ⟨0, 1, 1⟩ q192
                                                                         have q201 := Cash.Proof.mulL _ _ _ _ _ _ q198 q199 (@Cash.Proof.aj (Obj.El q2) q11 q85 q200)
                                                                         have q202 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos (Obj.El q2) q11 (⟨1, 0, 1⟩) rfl) q201 (Cash.L.negD _ _ 4 q197 (Cash.L.packD _ _ q195))
                                                                         have q203 := @Cash.L.unpackD (Obj.El q2) q11 (Cash.Proof.node q85 q200) Cash.Proof.Kind.eq q202
                                                                         have q204 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 16⟩) (⟨4, 0, 16⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q84) rfl
                                                                         have q205 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 16⟩) (⟨0, 2, 16⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q192) rfl
                                                                         let q206 := Cash.Proof.leaf ⟨0, 2, 16⟩ q192
                                                                         have q207 := @Cash.Proof.aj (Obj.El q2) q11 (Cash.Proof.leaf ⟨4, 0, 16⟩ q84) q206
                                                                         have q208 := Cash.Proof.heqMul _ _ _ q203 (Cash.Proof.mulL _ _ _ _ _ _ q204 q205 q207)
                                                                         have q209 := Cash.Proof.preB q7 _ _ _ 3 3 (@Cash.Proof.epsL (Obj.El q2) q11 Cash.Proof.eps)
                                                                         have q210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q209 rfl
                                                                         let q211 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 3 Cash.Proof.eps)
                                                                         have q212 := @Cash.L.linkAtom (Obj.El q2) q11 Cash.L.HRules.hyperLaw q211
                                                                         let q213 := Cash.Proof.pre q7 6 Cash.Proof.eps
                                                                         let q214 := Cash.Proof.leaf ⟨1, 0, 0⟩ q213
                                                                         have q215 := @Cash.L.linkAtom (Obj.El q2) q11 Cash.L.HRules.hyperLaw q214
                                                                         let q216 := Cash.Proof.pre (Cash.L.Lg q211) 1 Cash.Proof.eps
                                                                         have q217 := @Cash.Proof.aLeaf (Obj.El q2) q11 q216 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                         have q218 := @Cash.Proof.cLeaf (Obj.El q2) q11 q216 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                         let q219 := Cash.Proof.pre (Cash.L.Lg q214) 1 Cash.Proof.eps
                                                                         let q220 := Cash.Proof.leaf ⟨1, 0, 0⟩ q219
                                                                         have q221 := Cash.Proof.left0 _ _ _ _ _ q218 (@Cash.Proof.azl (Obj.El q2) q11 q220)
                                                                         have q222 := Cash.L.sqLinked _ _ _ _ _ _ q212 q215 q210 q217 q221
                                                                         have q223 := @Cash.Proof.cLeaf (Obj.El q2) q11 q219 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q224 := Cash.Proof.both _ _ _ _ _ _ _ q218 q223 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                                                                         have q225 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q216) rfl
                                                                         have q226 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q219) rfl
                                                                         have q227 := Cash.Proof.mulL _ _ _ _ _ _ q225 q226 (@Cash.Proof.aj _ _ _ _)
                                                                         have q228 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos (Obj.El q2) q11 (⟨1, 0, 1⟩) rfl) q227 (Cash.L.negD _ _ 4 q224 (Cash.L.packD _ _ q222))
                                                                         let q229 := Cash.Proof.leaf ⟨1, 0, 0⟩ q216
                                                                         have q230 := @Cash.L.unpackD (Obj.El q2) q11 (Cash.Proof.node q229 (Cash.Proof.leaf ⟨0, 1, 1⟩ q219)) Cash.Proof.Kind.eq q228
                                                                         have q231 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 16⟩) (⟨0, 32, 16⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q216) rfl
                                                                         have q232 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 16⟩) (⟨16, 0, 16⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q219) rfl
                                                                         have q233 := Cash.Proof.mulL _ _ _ _ _ _ q231 q232 (@Cash.Proof.aj _ _ _ _)
                                                                         have q234 := Cash.Proof.hadd _ _ _ _ _ q208 (Cash.Proof.heqMul _ _ _ q230 q233) (@Cash.Proof.both _ _ _ q206 _ _ _ _ _ (@Cash.Proof.aj _ _ _ _)
                                                                           (@Cash.Proof.aj _ _ q206 _) (@Cash.Proof.aj _ _ _ _))
                                                                         have q235 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q188 q234 (@Cash.Proof.both _ _ q94 _ _ _ _ _ _ (@Cash.Proof.right1 _ _ _ _ q94 _ _ (@Cash.Proof.aj _ _ q94 _)
                                                                           (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.right1 _ _ q206 _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ q206 _)) (@Cash.Proof.aj _ _ _ _))
                                                                         have q236 := @Cash.Proof.aLeaf (Obj.El q2) q11 q65 (⟨0, 66, 16⟩) (⟨1, 0, 0⟩) (⟨0, 49, 16⟩) rfl
                                                                         let q237 := Cash.Proof.leaf ⟨0, 49, 16⟩ q65
                                                                         have q238 := Cash.Proof.right1 _ _ _ _ _ q236 (@Cash.Proof.aj (Obj.El q2) q11 q177 q237)
                                                                         let q239 := Cash.Proof.node q177 q237
                                                                         let q240 := Cash.Proof.leaf ⟨16, 0, 16⟩ q219
                                                                         have q241 := Cash.Proof.right0 _ _ _ _ _ q238 (@Cash.Proof.aj (Obj.El q2) q11 q239 q240)
                                                                         let q242 := Cash.Proof.node q206 q171
                                                                         let q243 := Cash.Proof.node q239 q240
                                                                         have q244 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Obj.El q2) q11 q171 q206) q241 (@Cash.Proof.aj (Obj.El q2) q11 q242 q243)
                                                                         have q245 := @Cash.Proof.aLeaf (Obj.El q2) q11 q84 (⟨11, 0, 16⟩) (⟨4, 0, 16⟩) (⟨15, 0, 16⟩) rfl
                                                                         let q246 := Cash.Proof.leaf ⟨15, 0, 16⟩ q84
                                                                         let q247 := Cash.Proof.leaf ⟨0, 32, 16⟩ q216
                                                                         let q248 := Cash.Proof.node q94 q247
                                                                         have q249 := Cash.Proof.right0 _ _ _ _ _ q245 (@Cash.Proof.aj (Obj.El q2) q11 q246 q248)
                                                                         have q250 := @Cash.Proof.aj (Obj.El q2) q11 (Cash.Proof.node q246 q248) (Cash.Proof.node q242 q243)
                                                                         have q251 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q175 q235 (Cash.Proof.both _ _ _ _ _ _ _ q249 q244 q250)
                                                                         have q252 := @Cash.Proof.aLeaf (Obj.El q2) q11 q84 (⟨1, 0, 0⟩) (⟨15, 0, 16⟩) (⟨32, 0, 16⟩) rfl
                                                                         have q253 := @Cash.Proof.right0 (Obj.El q2) _ q94 q247 (Cash.Proof.leaf ⟨0, 1, 0⟩ q87) Cash.Proof.z q247 q156 (@Cash.Proof.azl (Obj.El q2) q11 q247)
                                                                         let q254 := Cash.Proof.leaf ⟨32, 0, 16⟩ q84
                                                                         have q255 := Cash.Proof.both _ _ _ _ _ _ _ q252 q253 (@Cash.Proof.aj (Obj.El q2) q11 q254 q247)
                                                                         have q256 := @Cash.Proof.aj (Obj.El q2) q11 (Cash.Proof.node (Cash.Proof.leaf ⟨7989494109307677262857, 0, 15178449999999⟩ Cash.Proof.eps) q81)
                                                                           (Cash.Proof.node q254 q247)
                                                                         have q257 := @Cash.Proof.aLeaf (Obj.El q2) q11 q65 (⟨0, 230528067474606, 303568⟩) (⟨0, 49, 16⟩) (⟨0, 230528068349599, 303568⟩) rfl
                                                                         let q258 := Cash.Proof.leaf ⟨0, 230528068349599, 303568⟩ q65
                                                                         have q259 := Cash.Proof.right1 _ _ _ _ _ q257 (@Cash.Proof.aj (Obj.El q2) q11 q177 q258)
                                                                         let q260 := Cash.Proof.node q177 q258
                                                                         have q261 := Cash.Proof.right0 _ _ _ _ _ q259 (@Cash.Proof.aj (Obj.El q2) q11 q260 q240)
                                                                         have q262 := @Cash.Proof.aj (Obj.El q2) q11 q242 (Cash.Proof.node q260 q240)
                                                                         have q263 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q255 q256) (Cash.Proof.right1 _ _ _ _ _ q261 q262) (@Cash.Proof.aj _ _ _ _)
                                                                         have q264 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q162 q251 q263
                                                                         let q266 := Cash.Proof.node (Cash.Proof.node q85 (Cash.Proof.leaf ⟨0, 1, 0⟩ q216)) q193
                                                                         have q267 := Cash.Proof.preB q7 _ _ _ 2 1 (@Cash.Proof.epsL (Obj.El q2) q11 Cash.Proof.eps)
                                                                         have q268 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q267 rfl
                                                                         have q269 := @Cash.Proof.cLeaf (Obj.El q2) q11 q192 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q270 := @Cash.Proof.left0 (Obj.El q2) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q84) q229 q85 Cash.Proof.z q229 q93 (@Cash.Proof.azl (Obj.El q2) q11 q229)
                                                                         have q271 := Cash.Proof.both _ _ _ _ _ _ _ q270 q269 (@Cash.Proof.azr (Obj.El q2) q11 q229)
                                                                         have q272 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q189 q90 q212 q268 (@Cash.Proof.ajs (Obj.El q2) q11 q193 q85) q271
                                                                         have q275 := fun (q273 : Cash.L.D q211 6) => Cash.L.Product.conflict _ _ _ q268 _ _ _ (Cash.L.refute _ _ q148) (Cash.L.refute _ _ q146) q273 rfl
                                                                         have q276 := @Cash.L.weaken (Obj.El q2) _ q211 1 3 rfl (Cash.L.refute _ _ q275)
                                                                         have q277 := @Cash.Proof.cLeaf (Obj.El q2) q11 q216 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q278 := Cash.Proof.both _ _ _ _ _ _ _ q155 q277 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                                                                         have q279 := Cash.Proof.both _ _ _ _ _ _ _ q278 q196 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                                                                         have q281 := fun (q265 : Cash.L.D q266 3) => Cash.L.orClash _ _ _ _ q272 q276 (Cash.L.negD _ _ _ q279 q265)
                                                                         have q282 := @Cash.L.unpackD (Obj.El q2) q11 q266 Cash.Proof.Kind.eq (Cash.L.refute _ _ q281)
                                                                         have q283 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 16⟩) (⟨0, 32, 16⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q192) rfl
                                                                         have q284 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 16⟩) (⟨0, 32, 16⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q84) rfl
                                                                         have q285 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 32, 16⟩) (⟨32, 0, 16⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q216) rfl
                                                                         let q286 := Cash.Proof.leaf ⟨0, 32, 16⟩ q84
                                                                         let q287 := Cash.Proof.leaf ⟨32, 0, 16⟩ q216
                                                                         have q288 := Cash.Proof.mulL _ _ _ _ _ _ q284 q285 (@Cash.Proof.aj (Obj.El q2) q11 q286 q287)
                                                                         let q289 := Cash.Proof.node q286 q287
                                                                         have q290 := @Cash.Proof.aj (Obj.El q2) q11 q289 (Cash.Proof.leaf ⟨0, 32, 16⟩ q192)
                                                                         have q291 := Cash.Proof.heqMul _ _ _ q282 (Cash.Proof.mulL _ _ _ _ _ _ q288 q283 q290)
                                                                         have q292 := @Cash.Proof.hpos (Obj.El q2) q11 (⟨1, 0, 17856⟩) rfl
                                                                         have q293 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q11 q65) rfl
                                                                         have q294 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q11 q140) (@Eq.refl Bool true)
                                                                         have q295 := @Cash.Proof.cLeaf (Obj.El q2) q11 q65 (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                                                         have q296 := @Cash.Proof.azr (Obj.El q2) q11 (Cash.Proof.leaf ⟨17857, 0, 0⟩ q140)
                                                                         have q297 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q64 q112 (@Cash.Proof.hpos (Obj.El q2) q11 (⟨2, 0, 0⟩) rfl) q114 q293 q294 (Cash.Proof.left1 _ _ _ _ _ q295 q296)
                                                                           (@Eq.refl Bool true)
                                                                         have q298 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q140) rfl
                                                                         have q299 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q65) rfl
                                                                         let q300 := Cash.Proof.leaf ⟨1, 0, 0⟩ q140
                                                                         let q301 := Cash.Proof.leaf ⟨0, 248776, 17856⟩ q65
                                                                         have q302 := Cash.Proof.mulL _ _ _ _ _ _ q298 q299 (@Cash.Proof.aj (Obj.El q2) q11 q300 q301)
                                                                         have q303 := Cash.L.posScaleD _ _ _ 1 q292 q302 (Cash.L.packD _ _ q297)
                                                                         have q304 := @Cash.L.unpackD (Obj.El q2) q11 (Cash.Proof.node q300 q301) Cash.Proof.Kind.gt q303
                                                                         have q305 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11, 0, 16⟩) (⟨11, 0, 16⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q140) rfl
                                                                         have q306 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨11, 0, 16⟩) (⟨0, 2736536, 303568⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q65) rfl
                                                                         let q307 := Cash.Proof.leaf ⟨11, 0, 16⟩ q140
                                                                         have q308 := @Cash.Proof.aj (Obj.El q2) q11 q307 (Cash.Proof.leaf ⟨0, 2736536, 303568⟩ q65)
                                                                         have q309 := Cash.Proof.hmul _ _ _ _ _ q304 q167 (Cash.Proof.mulL _ _ _ _ _ _ q305 q306 q308)
                                                                         have q310 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q291 q309 (@Cash.Proof.left1 _ _ q289 _ _ _ _ (@Cash.Proof.right0 _ _ q307 _ _ _ _ (@Cash.Proof.aj _ _ _ q307)
                                                                           (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ q289 _))
                                                                         have q311 := @Cash.Proof.aLeaf (Obj.El q2) q11 q192 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                         have q312 := @Cash.Proof.cLeaf (Obj.El q2) q11 q192 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                         let q313 := Cash.Proof.leaf ⟨2, 0, 0⟩ q192
                                                                         have q314 := @Cash.Proof.left1 (Obj.El q2) _ q81 (Cash.Proof.leaf ⟨0, 2, 0⟩ q192) q313 Cash.Proof.z q81 q312 (@Cash.Proof.azr (Obj.El q2) q11 q81)
                                                                         have q315 := Cash.L.sqLinked _ _ _ _ _ _ q189 q89 q40 q311 q314
                                                                         have q316 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q80) (@Eq.refl Bool true)
                                                                         have q317 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q192) rfl
                                                                         let q318 := Cash.Proof.leaf ⟨0, 1, 0⟩ q80
                                                                         have q319 := Cash.Proof.mulL _ _ _ _ _ _ q316 q317 (@Cash.Proof.aj (Obj.El q2) q11 q318 q313)
                                                                         have q320 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q315)) q319
                                                                         have q321 := @Cash.Proof.hpos (Obj.El q2) q11 (⟨50000000, 0, 34657358⟩) rfl
                                                                         have q322 := @Cash.Proof.cLeaf (Obj.El q2) q11 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                                         have q323 := Cash.Proof.left0 _ _ _ _ _ q322 (@Cash.Proof.azl (Obj.El q2) q11 q178)
                                                                         have q324 := Cash.Proof.both _ _ _ _ _ _ _ q322 q183 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                                                                         have q325 := Cash.L.negD _ _ 1 q324 (Cash.L.packD _ _ (Cash.L.log2Lower _ _ q64 q323))
                                                                         have q326 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q11 Cash.Proof.eps) rfl
                                                                         have q327 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q65) rfl
                                                                         have q328 := Cash.Proof.mulL _ _ _ _ _ _ q326 q327 (@Cash.Proof.aj _ _ _ _)
                                                                         have q329 := @Cash.Proof.cLeaf (Obj.El q2) q11 q65 (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                                         have q330 := Cash.Proof.both _ _ _ _ _ _ _ q24 q329 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                                                                         have q331 := Cash.L.negD _ _ _ q330 (Cash.L.posScaleD _ _ _ 2 q321 q328 q325)
                                                                         have q332 := @Cash.L.unpackD (Obj.El q2) q11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                           ⟨50000000, 0, 34657358⟩ q65)) Cash.Proof.Kind.gt q331
                                                                         have q333 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨7989494109307677262857, 0, 15178449999999⟩) (⟨0, 7989494109307677262857, 15178449999999⟩) (@Cash.Proof.epsL
                                                                           (Obj.El q2) q11 Cash.Proof.eps) rfl
                                                                         have q334 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨7989494109307677262857, 0, 15178449999999⟩) (⟨230528070800423, 0, 303568⟩) (@Cash.Proof.epsR
                                                                           (Obj.El q2) q11 q65) rfl
                                                                         have q335 := Cash.Proof.mulL _ _ _ _ _ _ q333 q334 (@Cash.Proof.aj _ _ _ _)
                                                                         have q336 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q320 (Cash.Proof.hmul _ _ _ _ _ q332 q74 q335) (@Cash.Proof.both _ _ q318 q313 _ _ _ _ _
                                                                           (@Cash.Proof.ajs _ _ q318 _) (@Cash.Proof.aj _ _ q313 _) (@Cash.Proof.aj _ _ _ _))
                                                                         let q338 := Cash.Proof.leaf ⟨1, 0, 1⟩ q213
                                                                         let q339 := Cash.Proof.pre (Cash.L.Lg q338) 1 Cash.Proof.eps
                                                                         let q340 := Cash.Proof.leaf ⟨1, 0, 0⟩ q339
                                                                         let q341 := Cash.Proof.pre (hlog q6) 1 Cash.Proof.eps
                                                                         let q342 := Cash.Proof.leaf ⟨0, 1, 0⟩ q341
                                                                         have q343 := @Cash.L.linkAtom (Obj.El q2) q11 Cash.L.HRules.hyperLaw q338
                                                                         have q344 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q213) rfl
                                                                         have q347 := fun (q345 : Cash.L.D q214 6) => Cash.L.Product.conflict _ _ _ q210 _ _ _ (Cash.L.refute _ _ q275) (Cash.L.refute _ _ q275) q345 rfl
                                                                         have q348 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos (Obj.El q2) q11 (⟨1, 0, 1⟩) rfl) q344 (Cash.L.refute _ _ q347)
                                                                         have q349 := @Cash.Rules.div_rule (Obj.El q2) q11 (q7 ^ 6 :) 2
                                                                         have q350 := Cash.Proof.powSucc _ _ _ _ _ q38 (@Cash.Proof.normAtom (Obj.El q2) q11 q7) q268
                                                                         have q351 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q11 Cash.Proof.eps) rfl
                                                                         have q352 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (Obj.El q2) q11 2) q351
                                                                         have q353 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q350 q210) q352 q344
                                                                         have q354 := @Eq.trans (Obj.El q2) (q7 ^ 6 / 2 :) (q7 ^ 6 * 2⁻¹ :) q338 q349 q353
                                                                         have q355 := @Cash.Proof.cLeaf (Obj.El q2) q11 q213 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                         have q356 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q11 q6) (Cash.Proof.normNeg _ _ _ q354 q355) (@Cash.Proof.ajs _ _ _ _)
                                                                         have q358 := @Cash.Proof.cLeaf (Obj.El q2) q11 q213 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                         let q359 := Cash.Proof.pre q6 1 Cash.Proof.eps
                                                                         have q360 := @Cash.Proof.cLeaf (Obj.El q2) q11 q359 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q361 := Cash.Proof.both _ _ _ _ _ _ _ q358 q360 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                                                                         have q362 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q213) rfl
                                                                         have q363 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q359) (@Eq.refl Bool true)
                                                                         have q364 := @Cash.Proof.aj (Obj.El q2) q11 q214 (Cash.Proof.leaf ⟨0, 2, 0⟩ q359)
                                                                         have q366 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q359) rfl
                                                                         have q367 := @Cash.Proof.aj (Obj.El q2) q11 q338 (Cash.Proof.leaf ⟨0, 1, 0⟩ q359)
                                                                         have q369 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q11 q6) (@Cash.Proof.normAtom _ _ _)
                                                                         have q370 := @Cash.Proof.cLeaf (Obj.El q2) q11 q359 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q371 := @Cash.Proof.left1 (Obj.El q2) _ q338 (Cash.Proof.leaf ⟨0, 1, 0⟩ q359) (Cash.Proof.leaf ⟨1, 0, 0⟩ q359) Cash.Proof.z q338 q370 (@Cash.Proof.azr
                                                                           (Obj.El q2) q11 q338)
                                                                         have q372 := @Cash.Proof.cLeaf (Obj.El q2) q11 q341 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q373 := Cash.Proof.left1 _ _ _ _ _ q372 (@Cash.Proof.azr (Obj.El q2) q11 q340)
                                                                         have q374 := @Cash.L.topD (Obj.El q2) q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q359)
                                                                         have q377 := @Cash.Proof.cLeaf (Obj.El q2) q11 q339 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q378 := Cash.Proof.both _ _ _ _ _ _ _ q377 q372 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                                                                         let q379 := Cash.Proof.leaf ⟨1, 0, 0⟩ q341
                                                                         have q381 := @Cash.Proof.hpos (Obj.El q2) q11 (⟨16, 0, 16⟩) rfl
                                                                         have q382 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 16⟩) (⟨0, 16, 16⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q339) rfl
                                                                         have q383 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 16⟩) (⟨16, 0, 16⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q341) rfl
                                                                         have q384 := Cash.Proof.mulL _ _ _ _ _ _ q382 q383 (@Cash.Proof.aj _ _ _ _)
                                                                         have q385 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 15⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q11 Cash.Proof.eps) rfl
                                                                         have q386 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (Obj.El q2) q11 16) q385
                                                                         have q387 := Cash.Proof.mLeaf _ _ _ (⟨17, 0, 0⟩) (⟨1, 0, 15⟩) (⟨17, 0, 15⟩) (@Cash.Proof.epsL (Obj.El q2) q11 Cash.Proof.eps) rfl
                                                                         have q388 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Obj.El q2) q11 17) q386 q387
                                                                         have q389 := Eq.trans (@Cash.Rules.div_rule (Obj.El q2) q11 17 16) q388
                                                                         have q390 := Cash.Proof.mLeaf _ _ _ (⟨17, 0, 15⟩) (⟨1, 0, 0⟩) (⟨17, 0, 15⟩) (@Cash.Proof.epsL (Obj.El q2) q11 q16) rfl
                                                                         have q391 := @Cash.Proof.cLeaf (Obj.El q2) q11 q341 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q392 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom _ _ _) q391
                                                                         have q393 := @Cash.Proof.ajs (Obj.El q2) q11 (Cash.Proof.leaf ⟨17, 0, 15⟩ q16) q342
                                                                         have q394 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q389 q53 q390) q392 q393
                                                                         have q395 := @And.right (0 < q6) (hlog q6 = q5) (Cash.L.HRules.exp q5)
                                                                         have q396 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q394 q395
                                                                         have q397 := @Cash.Proof.cLeaf (Obj.El q2) q11 q16 (⟨17, 0, 15⟩) (⟨0, 17, 15⟩) rfl
                                                                         have q398 := Cash.Proof.both _ _ _ _ _ _ _ q372 q397 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                                                                         have q399 := @Cash.L.unpackD (Obj.El q2) q11 (Cash.Proof.node q379 (Cash.Proof.leaf ⟨0, 17, 15⟩ q16)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q398
                                                                           (Cash.L.packD _ _ q396))
                                                                         have q400 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 16⟩) (⟨0, 16, 16⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q341) rfl
                                                                         have q401 := Cash.Proof.mLeaf _ _ _ (⟨0, 17, 15⟩) (⟨0, 16, 16⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q16) rfl
                                                                         have q402 := Cash.Proof.mulL _ _ _ _ _ _ q400 q401 (@Cash.Proof.aj _ _ _ q56)
                                                                         let q405 := Cash.Proof.node q340 (Cash.Proof.node q178 (Cash.Proof.leaf ⟨0, 1, 0⟩ q219))
                                                                         have q406 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q11 Cash.Proof.eps) rfl
                                                                         have q407 := Cash.L.ratio _ _ _ _ _ _ q21 q64 (@Cash.Proof.hpos (Obj.El q2) q11 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.hpos (Obj.El q2) q11 (⟨2, 0, 0⟩) rfl) q406 q66
                                                                         have q408 := @Cash.Proof.ajs (Obj.El q2) q11 q220 (Cash.Proof.leaf ⟨0, 1, 0⟩ q65)
                                                                         have q409 := @Cash.Proof.cLeaf (Obj.El q2) q11 q219 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q410 := Cash.Proof.both _ _ _ _ _ _ _ q183 q409 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                                                                         have q411 := Cash.Proof.left1 _ _ _ _ _ q410 (@Cash.Proof.azr (Obj.El q2) q11 q340)
                                                                         have q412 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q215 q407 q343 q344 q408 q411
                                                                         have q413 := @Cash.L.weaken (Obj.El q2) _ q214 1 3 rfl (Cash.L.refute _ _ q347)
                                                                         have q414 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos (Obj.El q2) q11 (⟨1, 0, 1⟩) rfl) q344 q413
                                                                         have q415 := fun (q404 : Cash.L.D q405 3) => Cash.L.orClash _ _ _ _ q412 q414 q404
                                                                         have q416 := @Cash.L.unpackD (Obj.El q2) q11 q405 Cash.Proof.Kind.eq (Cash.L.refute _ _ q415)
                                                                         have q417 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 16⟩) (⟨16, 0, 16⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q339) rfl
                                                                         have q418 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 16⟩) (⟨16, 0, 16⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q65) rfl
                                                                         have q419 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 16⟩) (⟨0, 16, 16⟩) (@Cash.Proof.epsR (Obj.El q2) q11 q219) rfl
                                                                         have q420 := Cash.Proof.mulL _ _ _ _ _ _ q418 q419 (@Cash.Proof.aj _ _ _ _)
                                                                         let q421 := Cash.Proof.leaf ⟨0, 16, 16⟩ q219
                                                                         have q422 := @Cash.Proof.aj (Obj.El q2) q11 (Cash.Proof.leaf ⟨16, 0, 16⟩ q339) (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 16⟩ q65) q421)
                                                                         have q423 := Cash.Proof.heqMul _ _ _ q416 (Cash.Proof.mulL _ _ _ _ _ _ q417 q420 q422)
                                                                         have q425 := @Cash.Proof.aLeaf (Obj.El q2) q11 q65 (⟨230528070800423, 0, 303568⟩) (⟨16, 0, 16⟩) (⟨230528071086135, 0, 303568⟩) rfl
                                                                         let q426 := Cash.Proof.leaf ⟨230528071086135, 0, 303568⟩ q65
                                                                         let q427 := Cash.Proof.node q56 q421
                                                                         have q428 := Cash.Proof.right0 _ _ _ _ _ q425 (@Cash.Proof.aj (Obj.El q2) q11 q426 q427)
                                                                         let q429 := Cash.Proof.node q426 q427
                                                                         have q430 := Cash.Proof.left1 _ _ _ _ _ q428 (@Cash.Proof.aj (Obj.El q2) q11 q313 q429)
                                                                         let q431 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 7989494109307677262857, 15178449999999⟩ Cash.Proof.eps) q318
                                                                         have q432 := @Cash.Proof.aj (Obj.El q2) q11 q431 (Cash.Proof.node q313 q429)
                                                                         have q434 := @Cash.Proof.aLeaf (Obj.El q2) q11 q192 (⟨0, 32, 16⟩) (⟨2, 0, 0⟩) (⟨2, 0, 16⟩) rfl
                                                                         let q435 := Cash.Proof.leaf ⟨2, 0, 16⟩ q192
                                                                         have q436 := Cash.Proof.left0 _ _ _ _ _ q434 (@Cash.Proof.aj (Obj.El q2) q11 q435 q307)
                                                                         have q437 := @Cash.Proof.aLeaf (Obj.El q2) q11 q65 (⟨0, 2736536, 303568⟩) (⟨230528071086135, 0, 303568⟩) (⟨230528068349599, 0, 303568⟩) rfl
                                                                         let q438 := Cash.Proof.leaf ⟨230528068349599, 0, 303568⟩ q65
                                                                         have q439 := Cash.Proof.right0 _ _ _ _ _ q437 (@Cash.Proof.aj (Obj.El q2) q11 q438 q427)
                                                                         let q440 := Cash.Proof.node q435 q307
                                                                         let q441 := Cash.Proof.node q438 q427
                                                                         have q442 := Cash.Proof.both _ _ _ _ _ _ _ q436 q439 (@Cash.Proof.aj (Obj.El q2) q11 q440 q441)
                                                                         have q443 := @Cash.Proof.aj (Obj.El q2) q11 (Cash.Proof.node q431 q289) (Cash.Proof.node q440 q441)
                                                                         have q444 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Obj.El q2) q11 q289 q431) q442 q443
                                                                         have q446 := @Cash.Proof.cLeaf (Obj.El q2) q11 q192 (⟨0, 2, 16⟩) (⟨2, 0, 16⟩) rfl
                                                                         have q447 := @Cash.Proof.cLeaf (Obj.El q2) q11 q140 (⟨0, 11, 16⟩) (⟨11, 0, 16⟩) rfl
                                                                         have q448 := @Cash.Proof.both (Obj.El q2) _ q206 q171 q435 q307 Cash.Proof.z Cash.Proof.z Cash.Proof.z q446 q447 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                                                                         have q449 := @Cash.Proof.cLeaf (Obj.El q2) q11 q65 (⟨0, 230528068349599, 303568⟩) (⟨230528068349599, 0, 303568⟩) rfl
                                                                         have q450 := @Cash.Proof.left1 (Obj.El q2) _ q177 q258 q438 Cash.Proof.z q177 q449 (@Cash.Proof.azr (Obj.El q2) q11 q177)
                                                                         have q451 := @Cash.Proof.cLeaf (Obj.El q2) q11 q219 (⟨16, 0, 16⟩) (⟨0, 16, 16⟩) rfl
                                                                         have q452 := @Cash.Proof.right1 (Obj.El q2) _ q56 q421 q240 Cash.Proof.z q56 q451 (@Cash.Proof.azr (Obj.El q2) q11 q56)
                                                                         have q453 := @Cash.Proof.both (Obj.El q2) _ q260 q240 q438 q427 q177 q56 (Cash.Proof.node q177 q56) q450 q452 (@Cash.Proof.aj (Obj.El q2) q11 q177 q56)
                                                                         have q454 := @Cash.Proof.azl (Obj.El q2) q11 (Cash.Proof.node q177 q56)
                                                                         have q455 := @Cash.Proof.cLeaf (Obj.El q2) q11 q84 (⟨32, 0, 16⟩) (⟨0, 32, 16⟩) rfl
                                                                         have q456 := @Cash.Proof.cLeaf (Obj.El q2) q11 q216 (⟨0, 32, 16⟩) (⟨32, 0, 16⟩) rfl
                                                                         have q457 := @Cash.Proof.both (Obj.El q2) _ q254 q247 q286 q287 Cash.Proof.z Cash.Proof.z Cash.Proof.z q455 q456 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                                                                         have q458 := @Cash.Proof.cLeaf (Obj.El q2) q11 Cash.Proof.eps (⟨7989494109307677262857, 0, 15178449999999⟩) (⟨0, 7989494109307677262857, 15178449999999⟩) rfl
                                                                         have q459 := Cash.Proof.both _ _ _ _ _ _ _ q458 q154 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                                                                         have q460 := Cash.Proof.both _ _ _ _ _ _ _ q459 q457 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)
                                                                         have q461 := Cash.Proof.both _ _ _ _ _ _ _ q460 (Cash.Proof.both _ _ _ _ _ _ _ q448 q453 q454) q454
                                                                         have q464 := fun (q1 : (¬q6 ≤ q7 ^ 6 / 2 :)) => have q357 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q356 (@Cash.Proof.negLE _ _ q6 _ q1) :);
                                                                           have q365 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos (Obj.El q2) q11 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q362 q363 q364) (Cash.L.negD _ _ 1 q361
                                                                           (Cash.L.packD _ _ q357)) :); have q368 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos (Obj.El q2) q11 (⟨1, 0, 1⟩) rfl)
                                                                           (Cash.Proof.mulL _ _ _ _ _ _ q344 q366 q367) q365 :); have q376 := (fun (q337 : Cash.L.D (Cash.Proof.node q340 q342) 5) =>
                                                                           Cash.L.OrderBox.conflict _ _ _ _ _ _ q343 q369 q371 q373 _ _ _ _ q348 q374 q368 q337 (@Eq.refl Bool true) :); have q380 := (@Cash.L.unpackD (Obj.El q2) q11
                                                                           (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q339) q379) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q378 (Cash.L.refute _ _ q376)) :);
                                                                           have q403 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q380 q381 q384) (Cash.Proof.heqMul _ _ _ q399 q402)
                                                                           (@Cash.Proof.left1 _ _ _ _ _ q56 _ (@Cash.Proof.right0 _ _ _ q56 _ _ q56 (@Cash.Proof.cLeaf _ _ q341 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ q56))
                                                                           (@Cash.Proof.aj _ _ _ q56)) :); have q424 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q403 q423 (@Cash.Proof.both _ _ _ q56 _ _ _ _ _
                                                                           (@Cash.Proof.cLeaf _ _ q339 _ _ (@Eq.refl Bool true)) (@Cash.Proof.right1 _ _ _ q421 q56 _ _ (@Cash.Proof.aj _ _ q56 q421) (@Cash.Proof.aj _ _ _ _))
                                                                           (@Cash.Proof.azl _ _ _)) :); have q433 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q336 q424 (Cash.Proof.left1 _ _ _ _ _ q430 q432) :);
                                                                           have q445 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q310 q433 q444 :);
                                                                           have q462 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q264 q445 q461 :); have q463 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q62 q462
                                                                           (@Cash.Proof.both _ _ q15 _ q177 q56 _ _ _ (@Cash.Proof.cLeaf _ _ q14 _ _ (@Eq.refl Bool true)) q55 (@Cash.Proof.azl (Obj.El q2) q11 Cash.Proof.z)) :);
                                                                           (Cash.Proof.hfalse q463 :)
                                                                         exact Classical.byContradiction q464)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := fixed ℝ
   let q3 := hexp (17 / 16 * hlog (hlog horizonH))
   let q4 := hexp q3
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q6 := N0 ^ 6
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q7 }
   let q9 : (Hy ℝ) := hnatCast N0
   have q10 := Cash.Proof.preB q9 _ _ _ 1 1 (@Cash.Proof.epsL (Obj.El q2) q8 Cash.Proof.eps)
   have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
   have q12 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ q9 _ (@Cash.Proof.normAtom _ _ q9)) q11
   have q13 := Cash.Proof.preB q9 _ _ _ 2 1 (@Cash.Proof.epsL (Obj.El q2) q8 Cash.Proof.eps)
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
   have q15 := Cash.Proof.powSucc _ _ _ _ _ q12 (@Cash.Proof.normAtom (Obj.El q2) q8 q9) q14
   have q16 := Cash.Proof.preB q9 _ _ _ 3 3 (@Cash.Proof.epsL (Obj.El q2) q8 Cash.Proof.eps)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q8 Cash.Proof.eps) rfl
   have q19 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (Obj.El q2) q8 2) q18
   let q20 := Cash.Proof.pre q9 6 Cash.Proof.eps
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q20) rfl
   have q22 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q15 q17) q19 q21
   have q23 := Eq.trans (@Cash.Rules.div_rule (Obj.El q2) q8 (q9 ^ 6 :) 2) q22
   have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 15)
   have q25 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
   let q26 := hexp (17 / 16 * hlog (hlog horizonH))
   let q27 := Cash.Proof.pre q26 1 Cash.Proof.eps
   have q28 := @Cash.Proof.cLeaf (Obj.El q2) q8 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q8 q26) q28
   let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
   have q31 := @Cash.Proof.ajs (Obj.El q2) q8 (Cash.Proof.leaf ⟨1, 0, 1⟩ q20) q30
   have q32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q23 q29 q31) h'
   have q33 := @Cash.Proof.cLeaf (Obj.El q2) q8 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q34 := @Cash.Proof.cLeaf (Obj.El q2) q8 q20 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
   let q36 := Cash.Proof.leaf ⟨0, 1, 1⟩ q20
   have q37 := @Cash.Proof.both (Obj.El q2) _ q30 (Cash.Proof.leaf ⟨1, 0, 1⟩ q20) q35 q36 Cash.Proof.z Cash.Proof.z Cash.Proof.z q33 q34 (@Cash.Proof.azl (Obj.El q2) q8 Cash.Proof.z)
   have q38 := @Cash.Proof.cLeaf (Obj.El q2) q8 q20 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q39 := Cash.Proof.both _ _ _ _ _ _ _ q28 q38 (@Cash.Proof.azl (Obj.El q2) q8 Cash.Proof.z)
   have q40 := Cash.L.negD _ _ 6 q39 (Cash.L.negD _ _ 5 q37 (Cash.L.packD _ _ q32))
   have q41 := @Cash.L.unpackD (Obj.El q2) q8 (Cash.Proof.node q30 (Cash.Proof.leaf ⟨1, 0, 1⟩ q20)) Cash.Proof.Kind.ge q40
   have q42 := @Cash.Proof.hpos (Obj.El q2) q8 (⟨100000000, 0, 69314718⟩) rfl
   have q43 := @Cash.L.linkAtom (Obj.El q2) q8 Cash.L.HRules.hyperLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   let q44 : (Obj.El q2) := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps
   have q45 := @Cash.Proof.cLeaf (Obj.El q2) q8 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q46 := @Cash.Proof.azr (Obj.El q2) q8 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q47 := Cash.L.log2Upper _ _ q43 (Cash.Proof.left1 _ _ _ _ _ q45 q46)
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q8 Cash.Proof.eps) rfl
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q44) rfl
   have q50 := Cash.Proof.mulL _ _ _ _ _ _ q48 q49 (@Cash.Proof.aj _ _ _ _)
   have q51 := Cash.L.posScaleD _ _ _ 1 q42 q50 (Cash.L.packD _ _ q47)
   have q52 := @Cash.L.unpackD (Obj.El q2) q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ q44)) Cash.Proof.Kind.gt q51
   have q53 := @Cash.Proof.hpos (Obj.El q2) q8 (⟨13387942507342420000000000000000000000000000, 0, 0⟩) rfl
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨13387942507342420000000000000000000000000000, 0, 0⟩) (⟨13387942507342420000000000000000000000000000, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q8 Cash.Proof.eps) rfl
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨13387942507342420000000000000000000000000000, 0, 0⟩) (⟨0, 19314718000000000000000000000000000000000000, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q44) rfl
   have q56 := Cash.Proof.mulL _ _ _ _ _ _ q54 q55 (@Cash.Proof.aj _ _ _ _)
   let q58 := Cash.Proof.pre q9 6 q44
   let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
   let q60 : (Hy ℝ) := hnatCast 2
   let q61 := Cash.Proof.pre (hlog q60) 1 Cash.Proof.eps
   let q62 := Cash.Proof.pre q9 6 q61
   let q63 := Cash.Proof.leaf ⟨0, 1, 0⟩ q62
   let q64 := Cash.Proof.node q59 q63
   have q65 := Cash.Proof.preL q9 _ _ _ 6 (@Cash.Proof.epsL (Obj.El q2) q8 q44)
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
   have q67 := Cash.Proof.preL q9 _ _ _ 6 (@Cash.Proof.epsL (Obj.El q2) q8 q61)
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q67 rfl
   let q69 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
   have q70 := @Cash.Proof.mulR (Obj.El q2) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) (Cash.Proof.leaf ⟨0, 1, 0⟩ q61) q69 q59 q63 q64 q66 q68 (@Cash.Proof.aj (Obj.El q2) q8 q59 q63)
   have q71 := Cash.L.linkSame _ _ _ _ (@Cash.L.linkGiven _ _ _ q60 _ _ (@Eq.trans _ q60 _ _ (@Cash.NSARules.nat_num 2 q5) (@Cash.Proof.normNat (Obj.El q2) q8 2)) (@Cash.Proof.normAtom _ _ _)) q43 (@Cash.Proof.left0 _ _ _ _ _ _ _ q45
     (@Cash.Proof.azl _ _ _))
   have q72 := @Cash.Proof.cLeaf (Obj.El q2) q8 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q73 := Cash.Proof.both _ _ _ _ _ _ _ q45 q72 (@Cash.Proof.azl (Obj.El q2) q8 Cash.Proof.z)
   have q75 := fun (q57 : Cash.L.D q64 3) => Cash.L.Product.conflict _ _ _ q70 _ 4 _ (@Cash.L.topD (Obj.El q2) q8 q69) (Cash.L.negD _ _ 4 q73 (Cash.L.packD _ _ q71)) q57 rfl
   have q76 := @Cash.L.unpackD (Obj.El q2) q8 q64 Cash.Proof.Kind.eq (Cash.L.refute _ _ q75)
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q58) (@Eq.refl Bool true)
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q62) (@Eq.refl Bool true)
   let q79 := Cash.Proof.leaf ⟨1, 0, 0⟩ q62
   have q80 := @Cash.Proof.aj (Obj.El q2) q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q58) q79
   have q81 := Cash.Proof.heqMul _ _ _ q76 (Cash.Proof.mulL _ _ _ _ _ _ q77 q78 q80)
   have q82 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q52 q53 q56) q81 (@Cash.Proof.right0 _ _ _ q79 _ _ _ (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
     (@Cash.Proof.aj _ _ _ q79))
   let q84 := Cash.Proof.pre q9 4 Cash.Proof.eps
   let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ q84
   let q86 := Cash.Proof.pre q9 3 Cash.Proof.eps
   let q87 := Cash.Proof.node q85 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ q86)
   have q88 := @Cash.Proof.hpos (Obj.El q2) q8 (⟨1, 0, 999999⟩) rfl
   have q89 := @Cash.Proof.cLeaf (Obj.El q2) q8 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
   have q90 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat (Obj.El q2) q8 1000000) q89
   have q91 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q8 q9) q90 (@Cash.Proof.ajs _ _ _ _)
   have q92 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q91 n
   have q93 := @Cash.Proof.cLeaf (Obj.El q2) q8 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
   let q94 := Cash.Proof.pre q9 1 Cash.Proof.eps
   have q95 := @Cash.Proof.cLeaf (Obj.El q2) q8 q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q96 := Cash.Proof.both _ _ _ _ _ _ _ q93 q95 (@Cash.Proof.azl (Obj.El q2) q8 Cash.Proof.z)
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q8 Cash.Proof.eps) rfl
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q94) rfl
   have q99 := Cash.Proof.mulL _ _ _ _ _ _ q97 q98 (@Cash.Proof.aj _ _ _ _)
   have q100 := Cash.L.posScaleD _ _ _ 6 q88 q99 (Cash.L.negD _ _ 5 q96 (Cash.L.packD _ _ q92))
   let q103 := Cash.Proof.pre q9 2 Cash.Proof.eps
   let q105 := Cash.Proof.leaf ⟨1, 0, 0⟩ q94
   have q106 := @Cash.L.linkAtom (Obj.El q2) q8 Cash.L.HRules.hyperLaw q105
   have q107 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q8 Cash.Proof.eps) rfl
   have q108 := @Cash.Proof.aLeaf (Obj.El q2) q8 q44 (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
   have q109 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q8 Cash.Proof.eps) rfl
   have q110 := @Cash.Proof.aLeaf (Obj.El q2) q8 q44 (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
   have q111 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q8 Cash.Proof.eps) rfl
   have q112 := @Cash.Proof.aLeaf (Obj.El q2) q8 q44 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q113 := Cash.L.assemble _ _ _ _ _ _ q43 q43 (@Cash.Proof.hpos (Obj.El q2) q8 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos (Obj.El q2) q8 (⟨2, 0, 0⟩) rfl) q111 q112
   have q114 := Cash.L.assemble _ _ _ _ _ _ q113 q43 (@Cash.Proof.hpos (Obj.El q2) q8 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos (Obj.El q2) q8 (⟨2, 0, 0⟩) rfl) q109 q110
   have q115 := Cash.L.assemble _ _ _ _ _ _ q114 q114 (@Cash.Proof.hpos (Obj.El q2) q8 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos (Obj.El q2) q8 (⟨8, 0, 0⟩) rfl) q107 q108
   have q116 := @Cash.L.linkAtom (Obj.El q2) q8 Cash.L.HRules.hyperLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
   have q117 := @Cash.Proof.hpos (Obj.El q2) q8 (⟨15625, 0, 0⟩) rfl
   have q118 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q8 Cash.Proof.eps) rfl
   have q119 := Cash.L.assemble _ _ _ _ _ _ q115 q116 (@Cash.Proof.hpos (Obj.El q2) q8 (⟨64, 0, 0⟩) rfl) q117 q118 (@Cash.Proof.aj _ _ _ _)
   have q120 := @Cash.Proof.left0 (Obj.El q2) _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q105 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q105 q93 (@Cash.Proof.azl (Obj.El q2) q8 q105)
   have q121 := @Cash.Proof.hpos (Obj.El q2) q8 (⟨1000000, 0, 0⟩) rfl
   have q122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q8 Cash.Proof.eps) rfl
   have q123 := Cash.L.packD _ _ (@Cash.Proof.hpos (Obj.El q2) q8 (⟨1, 0, 0⟩) rfl)
   have q124 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q8 Cash.Proof.eps) rfl
   have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q94) rfl
   have q126 := @Cash.Proof.aj (Obj.El q2) q8 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q105
   have q127 := @Cash.Proof.cLeaf (Obj.El q2) q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q128 := @Cash.Proof.cLeaf (Obj.El q2) q8 q94 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
   have q129 := Cash.Proof.both _ _ _ _ _ _ _ q127 q128 (@Cash.Proof.azl (Obj.El q2) q8 Cash.Proof.z)
   have q130 := Cash.L.posScaleD _ _ _ 5 q121 (Cash.Proof.mulL _ _ _ _ _ _ q124 q125 q126) (Cash.L.negD _ _ _ q129 q100)
   have q131 := @Cash.Proof.cLeaf (Obj.El q2) q8 q44 (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
   let q132 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q105) 1 Cash.Proof.eps)
   have q133 := Cash.Proof.left1 _ _ _ _ _ q131 (@Cash.Proof.azr (Obj.El q2) q8 q132)
   have q134 := @Cash.Proof.cLeaf (Obj.El q2) q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q135 := Cash.Proof.both _ _ _ _ _ _ _ q133 q134 (@Cash.Proof.azr (Obj.El q2) q8 q132)
   have q136 := @Cash.L.topD (Obj.El q2) q8 (Cash.Proof.node (Cash.Proof.node q132 (Cash.Proof.leaf ⟨0, 6, 0⟩ q44)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q138 := fun (q104 : Cash.L.D q105 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q106 q119 q120 q135 _ _ _ _ q104 (Cash.L.posScaleD _ _ _ 1 q121 q122 q123) q130 q136 (@Eq.refl Bool true)
   have q140 := fun (q102 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q103) 6) => Cash.L.Product.conflict _ _ _ q11 _ _ _ (Cash.L.refute _ _ q138) (Cash.L.refute _ _ q138) q102 rfl
   have q142 := fun (q101 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q86) 6) => Cash.L.Product.conflict _ _ _ q14 _ _ _ (Cash.L.refute _ _ q140) (Cash.L.refute _ _ q138) q101 rfl
   have q143 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q84) rfl
   have q144 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q86) rfl
   have q145 := Cash.Proof.mulL _ _ _ _ _ _ q143 q144 (@Cash.Proof.aj _ _ _ _)
   have q146 := @Cash.Proof.cLeaf (Obj.El q2) q8 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q147 := @Cash.Proof.cLeaf (Obj.El q2) q8 q86 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
   have q148 := Cash.Proof.both _ _ _ _ _ _ _ q146 q147 (@Cash.Proof.azl (Obj.El q2) q8 Cash.Proof.z)
   have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q8 q86) rfl
   have q151 := Cash.Proof.preB q9 _ _ _ 1 3 (@Cash.Proof.epsL (Obj.El q2) q8 Cash.Proof.eps)
   have q152 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999999⟩) (⟨1, 0, 0⟩) (⟨0, 1, 999999⟩) q151 rfl
   have q153 := Cash.Proof.mulL _ _ _ _ _ _ q150 q152 (@Cash.Proof.ajs _ _ _ _)
   have q155 := fun (q83 : Cash.L.D q87 2) => have q149 := (Cash.L.posScaleD _ _ _ 1 q88 q145 (Cash.L.negD _ _ _ q148 q83) :); (Cash.L.Product.conflict _ _ _ q153 _ _ _ q100 (Cash.L.refute _ _ q142) q149 (@Eq.refl Bool true) :)
   have q156 := @Cash.L.unpackD (Obj.El q2) q8 q87 Cash.Proof.Kind.ge (Cash.L.refute _ _ q155)
   have q157 := @Cash.Proof.hpos (Obj.El q2) q8 (⟨193147180000, 0, 0⟩) rfl
   have q158 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨193147180000, 0, 0⟩) (⟨193147180000, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q84) rfl
   have q159 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨193147180000, 0, 0⟩) (⟨0, 193147180000000000, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q86) rfl
   have q160 := Cash.Proof.mulL _ _ _ _ _ _ q158 q159 (@Cash.Proof.aj _ _ _ _)
   let q162 := hlog (q60 ^ q6)
   let q163 := Cash.Proof.pre q162 1 Cash.Proof.eps
   let q164 := Cash.Proof.leaf ⟨1, 0, 0⟩ q163
   let q165 := Cash.Proof.pre (hlog q4) 1 Cash.Proof.eps
   let q166 := Cash.Proof.leaf ⟨0, 1, 0⟩ q165
   let q168 := Cash.Proof.pre (q60 ^ q6) 1 Cash.Proof.eps
   have q169 := And.left (And.right (Cash.NSARules.hyper_powFacts q60 q6))
   have q175 := Eq.trans (@Cash.NSARules.nat_num _ q5) (@Cash.Proof.normNat (Obj.El q2) q8 2)
   have q176 := @Cash.Proof.cLeaf (Obj.El q2) q8 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q177 := @Cash.Proof.azl (Obj.El q2) q8 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
   have q178 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q8) (Cash.Proof.normNeg _ _ _ q175 q176) q177
   have q180 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q8 Cash.Proof.eps) rfl
   have q181 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos (Obj.El q2) q8 (⟨2, 0, 0⟩) rfl) q180 (Cash.L.negD _ _ 1 q127 q123)
   have q183 := fun (q174 : q60 ≤ 0) => have q179 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q178 q174 :); have q182 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q179) q181 :); (Cash.L.botD _ q182 :)
   have q184 := fun (q167 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q168) 6) => have q173 := (fun (q170 : (0 < q60 ^ q6 :)) => have q171 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _
     (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl (Obj.El q2) q8 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) q170 :); have q172 := (Cash.L.intersect _ 1 _
     (Cash.L.packD _ _ q171) q167 :); (Cash.L.botD _ q172 :) :); (Or.elim q169 q173 q183 :)
   have q185 := @Cash.Proof.cLeaf (Obj.El q2) q8 q168 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q186 := Eq.trans (Cash.NSARules.nat_hpow 2 q6) (@Cash.Proof.normAtom _ _ _)
   let q187 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)
   have q188 := @Cash.Proof.aj (Obj.El q2) q8 q187 (Cash.Proof.leaf ⟨0, 1, 0⟩ q168)
   have q189 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q8 q4) (Cash.Proof.normNeg _ _ _ q186 q185) q188
   have q191 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q8 q4) (@Cash.Proof.normAtom _ _ _)
   have q192 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q8 (q60 ^ q6 :)) (@Cash.Proof.normAtom (Obj.El q2) q8 q162)
   have q193 := @Cash.Proof.cLeaf (Obj.El q2) q8 q168 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q194 := @Cash.Proof.left1 (Obj.El q2) _ q187 (Cash.Proof.leaf ⟨0, 1, 0⟩ q168) (Cash.Proof.leaf ⟨1, 0, 0⟩ q168) Cash.Proof.z q187 q193 (@Cash.Proof.azr (Obj.El q2) q8 q187)
   have q195 := @Cash.Proof.cLeaf (Obj.El q2) q8 q163 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q196 := Cash.Proof.leaf ⟨1, 0, 0⟩ q165
   have q197 := Cash.Proof.left0 _ _ _ _ _ q195 (@Cash.Proof.azl (Obj.El q2) q8 q196)
   have q198 := @Cash.Proof.cLeaf (Obj.El q2) q8 q163 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q199 := @Cash.Proof.cLeaf (Obj.El q2) q8 q165 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q200 := Cash.Proof.both _ _ _ _ _ _ _ q198 q199 (@Cash.Proof.azl (Obj.El q2) q8 Cash.Proof.z)
   let q203 := Cash.Proof.leaf ⟨0, 1, 0⟩ q163
   let q208 := Cash.Proof.node q59 (Cash.Proof.leaf ⟨0, 34657359, 49999999⟩ q20)
   have q211 := fun (q209 : Cash.L.D q69 6) => Cash.L.Product.conflict _ _ _ q17 _ _ _ (Cash.L.refute _ _ q142) (Cash.L.refute _ _ q142) q209 rfl
   have q212 := @Cash.Proof.hpos (Obj.El q2) q8 (⟨50000000, 0, 34657358⟩) rfl
   have q213 := @Cash.Proof.cLeaf (Obj.El q2) q8 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q214 := @Cash.Proof.azl (Obj.El q2) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q44)
   have q215 := Cash.L.log2Lower _ _ q43 (Cash.Proof.left0 _ _ _ _ _ q213 q214)
   have q216 := @Cash.Proof.cLeaf (Obj.El q2) q8 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q217 := Cash.Proof.both _ _ _ _ _ _ _ q213 q216 (@Cash.Proof.azl (Obj.El q2) q8 Cash.Proof.z)
   have q218 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q8 Cash.Proof.eps) rfl
   have q219 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q44) rfl
   have q220 := Cash.Proof.mulL _ _ _ _ _ _ q218 q219 (@Cash.Proof.aj _ _ _ _)
   have q221 := Cash.L.posScaleD _ _ _ 2 q212 q220 (Cash.L.negD _ _ 1 q217 (Cash.L.packD _ _ q215))
   have q222 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q58) rfl
   have q223 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q20) rfl
   let q224 := Cash.Proof.leaf ⟨0, 50000000, 34657358⟩ q58
   have q225 := Cash.Proof.mulL _ _ _ _ _ _ q222 q223 (@Cash.Proof.aj (Obj.El q2) q8 q224 q69)
   have q226 := @Cash.Proof.cLeaf (Obj.El q2) q8 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q227 := @Cash.Proof.cLeaf (Obj.El q2) q8 q20 (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q228 := @Cash.Proof.both (Obj.El q2) _ q59 (Cash.Proof.leaf ⟨0, 34657359, 49999999⟩ q20) (Cash.Proof.leaf ⟨0, 1, 0⟩ q58) (Cash.Proof.leaf ⟨34657359, 0, 49999999⟩ q20) Cash.Proof.z Cash.Proof.z Cash.Proof.z q226 q227 (@Cash.Proof.azl
     (Obj.El q2) q8 Cash.Proof.z)
   have q230 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q20) rfl
   have q231 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 50000000, 34657358⟩) (⟨0, 50000000, 34657358⟩) q65 rfl
   have q232 := @Cash.Proof.mulR (Obj.El q2) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 50000000, 34657358⟩ q44) q69 q69 q224 (Cash.Proof.node q224 q69) q230 q231 (@Cash.Proof.ajs (Obj.El q2) q8 q69 q224)
   have q234 := fun (q207 : Cash.L.D q208 6) => have q229 := (Cash.L.posScaleD _ _ _ 5 q212 q225 (Cash.L.negD _ _ _ q228 q207) :); (Cash.L.Product.conflict _ _ _ q232 _ _ _ (Cash.L.refute _ _ q211) q221 q229 (@Eq.refl Bool true) :)
   have q235 := @Cash.L.unpackD (Obj.El q2) q8 q208 Cash.Proof.Kind.gt (Cash.L.refute _ _ q234)
   let q237 := Cash.Proof.pre q9 5 Cash.Proof.eps
   let q238 := Cash.Proof.node q69 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ q237)
   have q240 := Cash.Proof.preB q9 _ _ _ 4 1 (@Cash.Proof.epsL (Obj.El q2) q8 Cash.Proof.eps)
   have q241 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q240 rfl
   have q243 := Cash.Proof.preB q9 _ _ _ 2 2 (@Cash.Proof.epsL (Obj.El q2) q8 Cash.Proof.eps)
   have q244 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q243 rfl
   have q246 := fun (q242 : Cash.L.D q85 6) => Cash.L.Product.conflict _ _ _ q244 _ _ _ (Cash.L.refute _ _ q140) (Cash.L.refute _ _ q140) q242 rfl
   have q248 := fun (q239 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q237) 6) => Cash.L.Product.conflict _ _ _ q241 _ _ _ (Cash.L.refute _ _ q246) (Cash.L.refute _ _ q138) q239 rfl
   have q249 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q20) rfl
   have q250 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q237) rfl
   have q251 := Cash.Proof.mulL _ _ _ _ _ _ q249 q250 (@Cash.Proof.aj _ _ _ _)
   have q252 := @Cash.Proof.cLeaf (Obj.El q2) q8 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q253 := @Cash.Proof.cLeaf (Obj.El q2) q8 q237 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
   have q254 := Cash.Proof.both _ _ _ _ _ _ _ q252 q253 (@Cash.Proof.azl (Obj.El q2) q8 Cash.Proof.z)
   have q256 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q8 q237) rfl
   have q257 := Cash.Proof.preB q9 _ _ _ 1 5 (@Cash.Proof.epsL (Obj.El q2) q8 Cash.Proof.eps)
   have q258 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999999⟩) (⟨1, 0, 0⟩) (⟨0, 1, 999999⟩) q257 rfl
   have q259 := Cash.Proof.mulL _ _ _ _ _ _ q256 q258 (@Cash.Proof.ajs _ _ _ _)
   have q261 := fun (q236 : Cash.L.D q238 2) => have q255 := (Cash.L.posScaleD _ _ _ 1 q88 q251 (Cash.L.negD _ _ _ q254 q236) :); (Cash.L.Product.conflict _ _ _ q259 _ _ _ q100 (Cash.L.refute _ _ q248) q255 (@Eq.refl Bool true) :)
   have q262 := @Cash.L.unpackD (Obj.El q2) q8 q238 Cash.Proof.Kind.ge (Cash.L.refute _ _ q261)
   have q263 := @Cash.Proof.hpos (Obj.El q2) q8 (⟨9657359, 0, 49999999⟩) rfl
   have q264 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9657359, 0, 49999999⟩) (⟨9657359, 0, 49999999⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q20) rfl
   have q265 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨9657359, 0, 49999999⟩) (⟨0, 9657359, 49⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q237) rfl
   have q266 := Cash.Proof.mulL _ _ _ _ _ _ q264 q265 (@Cash.Proof.aj _ _ _ _)
   have q267 := @Cash.Proof.aLeaf (Obj.El q2) q8 q20 (⟨0, 34657359, 49999999⟩) (⟨9657359, 0, 49999999⟩) (⟨0, 1, 1⟩) rfl
   have q268 := Cash.Proof.left1 _ _ _ _ _ q267 (@Cash.Proof.aj (Obj.El q2) q8 q59 q36)
   let q269 := Cash.Proof.leaf ⟨0, 9657359, 49⟩ q237
   have q270 := @Cash.Proof.aj (Obj.El q2) q8 (Cash.Proof.node q59 q36) q269
   have q271 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q235 (Cash.Proof.hmul _ _ _ _ _ q262 q263 q266) (Cash.Proof.right0 _ _ _ _ _ q268 q270)
   have q272 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q8 Cash.Proof.eps) rfl
   have q273 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsL (Obj.El q2) q8 q94) rfl
   have q274 := Cash.Proof.mulR _ _ _ _ _ _ q272 q273 (@Cash.Proof.aj _ _ _ _)
   have q275 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999999⟩) (⟨1, 0, 0⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q94) rfl
   have q276 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999999⟩) (⟨0, 1, 999999⟩) (⟨1, 0, 999999999999⟩) q10 rfl
   have q277 := Cash.Proof.mulR _ _ _ _ _ _ q275 q276 (@Cash.Proof.ajs _ _ _ _)
   have q278 := @Cash.Proof.aLeaf (Obj.El q2) q8 q94 (⟨0, 1, 999999⟩) (⟨0, 1, 999999⟩) (⟨0, 1, 499999⟩) rfl
   let q279 := Cash.Proof.leaf ⟨1, 0, 999999999999⟩ q103
   have q280 := @Cash.Proof.aj (Obj.El q2) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q279
   have q281 := @Cash.Proof.aj (Obj.El q2) q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q279) (Cash.Proof.leaf ⟨0, 1, 499999⟩ q94)
   have q282 := Cash.Proof.mulL _ _ _ _ _ _ q274 q277 (Cash.Proof.both _ _ _ _ _ _ _ q280 q278 q281)
   have q283 := Cash.L.unpackD _ _ (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q282))
   have q284 := @Cash.Proof.hpos (Obj.El q2) q8 (⟨193147180000000000000000000000000000, 0, 0⟩) rfl
   have q285 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 499999⟩) (⟨193147180000000000000000000000000000, 0, 0⟩) (⟨0, 386294360000000000000000000000, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q94) rfl
   have q286 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨193147180000000000000000000000000000, 0, 0⟩) (⟨193147180000000000000000000000000000, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q8 Cash.Proof.eps) rfl
   have q287 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999999999⟩) (⟨193147180000000000000000000000000000, 0, 0⟩) (⟨193147180000000000000000, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q103) rfl
   have q288 := Cash.Proof.mulL _ _ _ _ _ _ q286 q287 (@Cash.Proof.aj _ _ _ _)
   let q289 := Cash.Proof.leaf ⟨193147180000000000000000, 0, 0⟩ q103
   let q290 := Cash.Proof.leaf ⟨0, 386294360000000000000000000000, 0⟩ q94
   have q291 := @Cash.Proof.aj (Obj.El q2) q8 (Cash.Proof.node (Cash.Proof.leaf ⟨193147180000000000000000000000000000, 0, 0⟩ Cash.Proof.eps) q289) q290
   have q292 := Cash.Proof.hmul _ _ _ _ _ q283 q284 (Cash.Proof.mulL _ _ _ _ _ _ q288 q285 q291)
   have q293 := @Cash.Proof.cLeaf (Obj.El q2) q8 q44 (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q294 := Cash.Proof.both _ _ _ _ _ _ _ q127 q293 (@Cash.Proof.azl (Obj.El q2) q8 Cash.Proof.z)
   have q295 := @Cash.L.unpackD (Obj.El q2) q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ q44)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q294 q221)
   have q296 := @Cash.Proof.hpos (Obj.El q2) q8 (⟨13387942314195240000000000000000000000000000, 0, 0⟩) rfl
   have q297 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨13387942314195240000000000000000000000000000, 0, 0⟩) (⟨0, 13387942314195240000000000000000000000000000, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q8 Cash.Proof.eps) rfl
   have q298 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨13387942314195240000000000000000000000000000, 0, 0⟩) (⟨19314718000000000000000000000000000000000000, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q44) rfl
   have q299 := Cash.Proof.mulL _ _ _ _ _ _ q297 q298 (@Cash.Proof.aj _ _ _ _)
   have q300 := @Cash.Proof.aLeaf (Obj.El q2) q8 Cash.Proof.eps (⟨193147180000000000000000000000000000, 0, 0⟩) (⟨0, 13387942314195240000000000000000000000000000, 0⟩) (⟨0, 13387942121048060000000000000000000000000000, 0⟩) rfl
   let q301 := Cash.Proof.leaf ⟨19314718000000000000000000000000000000000000, 0, 0⟩ q44
   let q302 : (Obj.El q2) := Cash.Proof.leaf ⟨0, 13387942121048060000000000000000000000000000, 0⟩ Cash.Proof.eps
   let q303 := Cash.Proof.node q289 q301
   have q304 := Cash.Proof.both _ _ _ _ _ _ _ q300 (@Cash.Proof.aj (Obj.El q2) q8 q289 q301) (@Cash.Proof.aj (Obj.El q2) q8 q302 q303)
   have q305 := @Cash.Proof.aj (Obj.El q2) q8 (Cash.Proof.node q302 q303) q290
   have q306 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q292 (Cash.Proof.hmul _ _ _ _ _ q295 q296 q299) (Cash.Proof.left0 _ _ _ _ _ q304 q305)
   have q307 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q271 q306 (@Cash.Proof.both _ _ _ q269 _ q290 _ _ _ (@Cash.Proof.both _ _ q59 q36 q302 q303 _ _ _ (@Cash.Proof.ajs _ _ q59 q302) (@Cash.Proof.aj _ _ q36 q303)
     (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ q269 q290) (@Cash.Proof.aj _ _ _ _))
   have q308 := @Cash.Proof.aLeaf (Obj.El q2) q8 Cash.Proof.eps (⟨13387942507342420000000000000000000000000000, 0, 0⟩) (⟨0, 13387942121048060000000000000000000000000000, 0⟩) (⟨386294360000000000000000000000000000, 0, 0⟩) rfl
   have q309 := @Cash.Proof.cLeaf (Obj.El q2) q8 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q310 : (Obj.El q2) := Cash.Proof.leaf ⟨386294360000000000000000000000000000, 0, 0⟩ Cash.Proof.eps
   have q311 := Cash.Proof.both _ _ _ _ _ _ _ q308 q309 (@Cash.Proof.azr (Obj.El q2) q8 q310)
   let q312 := Cash.Proof.leaf ⟨193147180000, 0, 0⟩ q84
   have q313 := Cash.Proof.left0 _ _ _ _ _ q311 (@Cash.Proof.aj (Obj.El q2) q8 q310 q312)
   have q314 := @Cash.Proof.cLeaf (Obj.El q2) q8 q44 (⟨0, 19314718000000000000000000000000000000000000, 0⟩) (⟨19314718000000000000000000000000000000000000, 0, 0⟩) rfl
   have q315 := @Cash.Proof.right1 (Obj.El q2) _ q289 q301 (Cash.Proof.leaf ⟨0, 19314718000000000000000000000000000000000000, 0⟩ q44) Cash.Proof.z q289 q314 (@Cash.Proof.azr (Obj.El q2) q8 q289)
   let q316 := Cash.Proof.node q203 q36
   have q317 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q8 q203 q36) q315 (@Cash.Proof.aj (Obj.El q2) q8 q316 q289)
   let q318 := Cash.Proof.node q310 q312
   let q319 := Cash.Proof.node q316 q289
   have q320 := Cash.Proof.both _ _ _ _ _ _ _ q313 q317 (@Cash.Proof.aj (Obj.El q2) q8 q318 q319)
   let q321 := Cash.Proof.node (Cash.Proof.node q196 (Cash.Proof.leaf ⟨0, 193147180000000000, 0⟩ q86)) q79
   let q322 := Cash.Proof.node q269 q290
   have q323 := @Cash.Proof.aj (Obj.El q2) q8 (Cash.Proof.node q318 q319) (Cash.Proof.node q321 q322)
   have q324 := Cash.Proof.both _ _ _ _ _ _ _ q320 (@Cash.Proof.aj (Obj.El q2) q8 q321 q322) q323
   have q326 := @And.right (0 < q4) (hlog q4 = q3) (Cash.L.HRules.exp q3)
   have q327 := @Cash.Proof.cLeaf (Obj.El q2) q8 q165 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q328 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom _ _ _) q327
   have q329 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q8 q26) q328 (@Cash.Proof.aj (Obj.El q2) q8 q35 q166)
   have q330 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q329 q326
   have q332 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q8 q103) rfl
   have q333 := Cash.Proof.preB q9 _ _ _ 1 2 (@Cash.Proof.epsL (Obj.El q2) q8 Cash.Proof.eps)
   have q334 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999999⟩) (⟨1, 0, 0⟩) (⟨0, 1, 999999⟩) q333 rfl
   have q335 := Cash.Proof.mulL _ _ _ _ _ _ q332 q334 (@Cash.Proof.aj _ _ _ _)
   have q337 := fun (q331 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q103) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q86)) 1) => Cash.L.Product.conflict _ _ _ q335 _ _ _ q100 (Cash.L.refute _ _ q140) q331 (@Eq.refl Bool true)
   have q338 := @Cash.Proof.cLeaf (Obj.El q2) q8 q103 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q339 := @Cash.Proof.cLeaf (Obj.El q2) q8 q86 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
   have q340 := Cash.Proof.both _ _ _ _ _ _ _ q338 q339 (@Cash.Proof.azl (Obj.El q2) q8 Cash.Proof.z)
   have q341 := @Cash.L.unpackD (Obj.El q2) q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q103) (Cash.Proof.leaf ⟨1, 0, 999999⟩ q86)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q340 (Cash.L.refute _ _ q337))
   have q342 := @Cash.Proof.hpos (Obj.El q2) q8 (⟨193147180000000000000000, 0, 0⟩) rfl
   have q343 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨193147180000000000000000, 0, 0⟩) (⟨0, 193147180000000000000000, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q103) rfl
   have q344 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨193147180000000000000000, 0, 0⟩) (⟨193147180000000000, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q86) rfl
   have q345 := Cash.Proof.mulL _ _ _ _ _ _ q343 q344 (@Cash.Proof.aj _ _ _ _)
   have q346 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q330)) (Cash.Proof.hmul _ _ _ _ _ q341 q342 q345) (@Cash.Proof.both _ _ q35 q166 _ _ _ _ _ (@Cash.Proof.aj _ _ q35 _)
     (@Cash.Proof.aj _ _ q166 _) (@Cash.Proof.aj _ _ _ _))
   have q347 := @Cash.Proof.cLeaf (Obj.El q2) q8 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q348 := @Cash.Proof.both (Obj.El q2) _ q203 q79 q164 q63 Cash.Proof.z Cash.Proof.z Cash.Proof.z q195 q347 (@Cash.Proof.azl (Obj.El q2) q8 Cash.Proof.z)
   have q349 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q8 q162) q198
   have q350 := Eq.trans (Cash.NSARules.nat_pow N0 6) (Cash.Proof.powDouble _ _ _ _ q15 q17)
   have q351 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
   have q352 := @Cash.Proof.normMul (Obj.El q2) _ (hnatCast q6) (hlog q60) q69 (Cash.Proof.leaf ⟨1, 0, 0⟩ q61) q79 q350 (@Cash.Proof.normAtom (Obj.El q2) q8 (hlog q60)) q351
   have q353 := Cash.Proof.normSub _ _ _ _ _ q352 q349 (@Cash.Proof.ajs (Obj.El q2) q8 q79 q203)
   have q354 := And.right (And.right (Cash.L.HRules.hnpow q60 q6))
   have q355 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q353 (And.right q354)
   have q356 := @Cash.L.negD (Obj.El q2) _ (Cash.Proof.node q203 q79) (Cash.Proof.node q164 q63) 4 q348 (Cash.L.packD _ _ q355)
   have q357 := @Cash.L.unpackD (Obj.El q2) q8 (Cash.Proof.node q164 q63) Cash.Proof.Kind.eq q356
   have q358 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q346 q357 (@Cash.Proof.both _ _ _ _ q164 q63 _ _ _ (@Cash.Proof.left1 _ _ q35 _ q164 _ _ (@Cash.Proof.ajs _ _ _ q164) (@Cash.Proof.aj _ _ q35 _)) (@Cash.Proof.aj _ _ _ q63)
     (@Cash.Proof.aj _ _ _ _))
   have q360 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q8 q84) rfl
   have q361 := Cash.Proof.preB q9 _ _ _ 1 4 (@Cash.Proof.epsL (Obj.El q2) q8 Cash.Proof.eps)
   have q362 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 999999⟩) (⟨1, 0, 0⟩) (⟨0, 1, 999999⟩) q361 rfl
   have q363 := Cash.Proof.mulL _ _ _ _ _ _ q360 q362 (@Cash.Proof.aj _ _ q85 _)
   have q365 := fun (q359 : Cash.L.D (Cash.Proof.node q85 (Cash.Proof.leaf ⟨0, 1, 999999⟩ q237)) 1) => Cash.L.Product.conflict _ _ _ q363 _ _ _ q100 (Cash.L.refute _ _ q246) q359 (@Eq.refl Bool true)
   have q366 := @Cash.Proof.cLeaf (Obj.El q2) q8 q237 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
   have q367 := Cash.Proof.both _ _ _ _ _ _ _ q146 q366 (@Cash.Proof.azl (Obj.El q2) q8 Cash.Proof.z)
   have q368 := @Cash.L.unpackD (Obj.El q2) q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q84) (Cash.Proof.leaf ⟨1, 0, 999999⟩ q237)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q367 (Cash.L.refute _ _ q365))
   have q369 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨193147180000, 0, 0⟩) (⟨0, 193147180000, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q84) rfl
   have q370 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨193147180000, 0, 0⟩) (⟨9657359, 0, 49⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q237) rfl
   have q371 := Cash.Proof.mulL _ _ _ _ _ _ q369 q370 (@Cash.Proof.aj _ _ _ _)
   have q372 := @Cash.Proof.hpos (Obj.El q2) q8 (⟨386294360000000000000000000000000000, 0, 0⟩) rfl
   have q373 := @Cash.L.unpackD (Obj.El q2) q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 999999⟩ q94)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q129 q100)
   have q374 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨386294360000000000000000000000000000, 0, 0⟩) (⟨0, 386294360000000000000000000000000000, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q8 Cash.Proof.eps) rfl
   have q375 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨386294360000000000000000000000000000, 0, 0⟩) (⟨386294360000000000000000000000, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q94) rfl
   have q376 := Cash.Proof.mulL _ _ _ _ _ _ q374 q375 (@Cash.Proof.aj _ _ _ _)
   let q377 : (Obj.El q2) := Cash.Proof.leaf ⟨0, 386294360000000000000000000000000000, 0⟩ Cash.Proof.eps
   let q378 := Cash.Proof.leaf ⟨0, 193147180000, 0⟩ q84
   let q379 := Cash.Proof.leaf ⟨386294360000000000000000000000, 0, 0⟩ q94
   let q380 := Cash.Proof.leaf ⟨9657359, 0, 49⟩ q237
   let q381 := Cash.Proof.node q380 q379
   have q382 := @Cash.Proof.aj (Obj.El q2) q8 (Cash.Proof.node q377 q378) q381
   have q383 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q8 q377 q378) (@Cash.Proof.ajs (Obj.El q2) q8 q379 q380) q382
   have q384 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q373 q372 q376) (Cash.Proof.hmul _ _ _ _ _ q368 q157 q371) q383
   let q385 := Cash.Proof.node q378 q35
   have q386 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs (Obj.El q2) q8 q35 q378) (@Cash.Proof.aj (Obj.El q2) q8 q377 q385)
   let q387 := Cash.Proof.node q377 q385
   let q388 := Cash.Proof.node q164 (Cash.Proof.leaf ⟨0, 193147180000000000000000, 0⟩ q103)
   have q389 := Cash.Proof.left0 _ _ _ _ _ q386 (@Cash.Proof.aj (Obj.El q2) q8 q387 q388)
   let q390 := Cash.Proof.node (Cash.Proof.node q166 (Cash.Proof.leaf ⟨193147180000000000, 0, 0⟩ q86)) q63
   have q391 := @Cash.Proof.aj (Obj.El q2) q8 (Cash.Proof.node q387 q388) (Cash.Proof.node q390 q381)
   have q392 := Cash.Proof.both _ _ _ _ _ _ _ q389 (@Cash.Proof.aj (Obj.El q2) q8 q390 q381) q391
   have q393 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q358 q384 q392
   have q394 := @Cash.Proof.cLeaf (Obj.El q2) q8 Cash.Proof.eps (⟨386294360000000000000000000000000000, 0, 0⟩) (⟨0, 386294360000000000000000000000000000, 0⟩) rfl
   have q395 := @Cash.Proof.cLeaf (Obj.El q2) q8 q84 (⟨193147180000, 0, 0⟩) (⟨0, 193147180000, 0⟩) rfl
   have q396 := @Cash.Proof.right0 (Obj.El q2) _ q378 q35 q312 Cash.Proof.z q35 q395 (@Cash.Proof.azl (Obj.El q2) q8 q35)
   have q397 := @Cash.Proof.both (Obj.El q2) _ q310 q312 q377 q385 Cash.Proof.z q35 q35 q394 q396 (@Cash.Proof.azl (Obj.El q2) q8 q35)
   have q398 := @Cash.Proof.left0 (Obj.El q2) _ q203 q36 q164 Cash.Proof.z q36 q195 (@Cash.Proof.azl (Obj.El q2) q8 q36)
   have q399 := @Cash.Proof.cLeaf (Obj.El q2) q8 q103 (⟨193147180000000000000000, 0, 0⟩) (⟨0, 193147180000000000000000, 0⟩) rfl
   have q400 := @Cash.Proof.both (Obj.El q2) _ q316 q289 q164 (Cash.Proof.leaf ⟨0, 193147180000000000000000, 0⟩ q103) q36 Cash.Proof.z q36 q398 q399 (@Cash.Proof.azr (Obj.El q2) q8 q36)
   have q401 := Cash.Proof.both _ _ _ _ _ _ _ q397 q400 (@Cash.Proof.aj (Obj.El q2) q8 q35 q36)
   have q402 := @Cash.Proof.cLeaf (Obj.El q2) q8 q237 (⟨0, 9657359, 49⟩) (⟨9657359, 0, 49⟩) rfl
   have q403 := @Cash.Proof.cLeaf (Obj.El q2) q8 q94 (⟨0, 386294360000000000000000000000, 0⟩) (⟨386294360000000000000000000000, 0, 0⟩) rfl
   have q404 := Cash.Proof.both _ _ _ _ _ _ _ q402 q403 (@Cash.Proof.azl (Obj.El q2) q8 Cash.Proof.z)
   have q405 := @Cash.Proof.cLeaf (Obj.El q2) q8 q86 (⟨0, 193147180000000000, 0⟩) (⟨193147180000000000, 0, 0⟩) rfl
   have q406 := Cash.Proof.both _ _ _ _ _ _ _ q327 q405 (@Cash.Proof.azl (Obj.El q2) q8 Cash.Proof.z)
   have q407 := Cash.Proof.both _ _ _ _ _ _ _ q406 q347 (@Cash.Proof.azl (Obj.El q2) q8 Cash.Proof.z)
   have q408 := Cash.Proof.both _ _ _ _ _ _ _ q407 q404 (@Cash.Proof.azl (Obj.El q2) q8 Cash.Proof.z)
   have q409 := Cash.Proof.both _ _ _ _ _ _ _ q401 q408 (@Cash.Proof.azr _ _ _)
   have q412 := fun (q1 : (¬q4 ≤ hnatCast (2 ^ q6) :)) => have q190 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q189 (@Cash.Proof.negLE _ _ q4 _ q1) :); have q202 := (fun (q161 : Cash.L.D (Cash.Proof.node q164 q166) 5) =>
     Cash.L.OrderBox.conflict _ _ _ _ _ _ q191 q192 q194 q197 _ _ 1 6 (@Cash.L.topD (Obj.El q2) q8 q187) (Cash.L.refute _ _ q184) (Cash.L.packD _ _ q190) (Cash.L.negD _ _ _ q200 q161) (@Eq.refl Bool true) :); have q204 := (@Cash.L.unpackD
     (Obj.El q2) q8 (Cash.Proof.node q203 q196) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q200 (Cash.L.refute _ _ q202)) :); have q205 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q156 q157 q160) q204
     (@Cash.Proof.both _ _ _ _ q203 q196 _ _ _ (@Cash.Proof.aj _ _ _ q203) (@Cash.Proof.ajs _ _ _ q196) (@Cash.Proof.aj _ _ _ _)) :); have q206 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q82 q205
     (@Cash.Proof.both _ _ _ q79 _ _ _ _ _ (@Cash.Proof.both _ _ _ _ _ q203 _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.ajs _ _ _ q203) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.ajs _ _ q79 _) (@Cash.Proof.aj _ _ _ _)) :);
     have q325 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q206 q307 q324 :); have q410 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q325 q393 q409 :);
     have q411 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q41 q410 q37 :); (Cash.Proof.hfalse q411 :)
   exact Classical.byContradiction q412)

theorem logM : 0 < (M : ℝˢ) ∧ hlog M = (J : ℝˢ)*hlog 2 := by
  unfold M; constructor <;> (first
                             | (set_option backward.isDefEq.respectTransparency false in
                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                let q3 : (Hy ℝ) := hnatCast 2
                                have q4 := And.left (And.right (Cash.NSARules.hyper_powFacts q3 J))
                                have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q7 : (Cash.Proof.Setup (Hy ℝ)) := { f := instFieldHy, o := instLinearOrderHy, h := q6 }
                                let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (q3 ^ J) 1 Cash.Proof.eps)
                                have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Hy ℝ) q7) (@Cash.Proof.azl (Hy ℝ) q7 Cash.Proof.z)
                                have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q7 (q3 ^ J :)) q12 (@Cash.Proof.azr (Hy ℝ) q7 q10)
                                have q18 := Eq.trans (@Cash.NSARules.nat_num _ q2) (@Cash.Proof.normNat (Hy ℝ) q7 2)
                                have q19 := @Cash.Proof.cLeaf (Hy ℝ) q7 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                have q20 := @Cash.Proof.azl (Hy ℝ) q7 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Hy ℝ) q7) (Cash.Proof.normNeg _ _ _ q18 q19) q20
                                have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL (Hy ℝ) q7 Cash.Proof.eps) rfl
                                have q24 := @Cash.Proof.cLeaf (Hy ℝ) q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q25 := Cash.L.packD _ _ (@Cash.Proof.hpos (Hy ℝ) q7 (⟨1, 0, 0⟩) rfl)
                                have q26 := Cash.L.negD _ _ _ q24 (Cash.L.weaken _ 1 5 rfl q25)
                                have q27 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos (Hy ℝ) q7 (⟨2, 0, 0⟩) rfl) q23 q26
                                have q29 := fun (q17 : q3 < 0) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q21 q17 :); have q28 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q22) q27 :); (Cash.L.botD _ q28 :)
                                have q31 := fun (q9 : Cash.L.D q10 2) => have q16 := (fun (q11 : (0 ≤ q3 ^ J :)) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 q11 :); (Cash.L.botD _ (Cash.L.intersect _ 5 _
                                  (Cash.L.packD _ _ q14) q9) :) :); (Or.elim (And.left (Cash.NSARules.hyper_powFacts q3 J)) q16 q29 :)
                                have q32 := Eq.trans (Cash.NSARules.nat_hpow 2 J) (@Cash.Proof.normAtom (Hy ℝ) q7 (q3 ^ J :))
                                have q33 := @Cash.Proof.cLeaf (Hy ℝ) q7 (Cash.Proof.pre (q3 ^ J) 1 Cash.Proof.eps :) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q34 := @Cash.Proof.azl (Hy ℝ) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (q3 ^ J) 1 Cash.Proof.eps) :)
                                have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Hy ℝ) q7) (Cash.Proof.normNeg _ _ _ q32 q33) q34
                                have q37 := @Cash.Proof.cLeaf (Hy ℝ) q7 (Cash.Proof.pre (q3 ^ J) 1 Cash.Proof.eps :) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q43 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos (Hy ℝ) q7 (⟨2, 0, 0⟩) rfl) q23 (Cash.L.negD _ _ 1 q24 q25)
                                have q45 := fun (q41 : q3 ≤ 0) => have q42 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 q41 :); have q44 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q42) q43 :); (Cash.L.botD _ q44 :)
                                have q46 := fun (q1 : (@Not (@LT.lt (Hy ℝ) _ 0 (hnatCast (2 ^ J))) :)) => have q36 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q35 (Cash.Proof.negLT _ _ _ q1) :); have q38 := (Cash.L.intersect _ _ 6
                                  (Cash.L.refute _ _ q31) (Cash.L.negD _ _ 5 q37 (Cash.L.packD _ _ q36)) :); have q40 := (fun (q5 : (0 < q3 ^ J :)) => have q8 := (@Cash.Proof.certify _ q7 Cash.Proof.Kind.gt _ _ _
                                  (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) q5 :);
                                  have q39 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q8) (@Cash.L.weaken (Hy ℝ) _ q10 4 6 rfl q38) :); (Cash.L.botD _ q39 :) :); (Or.elim q4 q40 q45 :)
                                exact Classical.byContradiction q46)
                             | (set_option backward.isDefEq.respectTransparency false in
                                let q2 := fixed ℝ
                                have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                let q4 := hlog (hnatCast (2 ^ J))
                                let q5 : (Hy ℝ) := hnatCast J
                                let q6 := q5 * hlog 2
                                have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q8 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q7 }
                                have q9 := @Cash.L.linkAtom (Obj.El q2) q8 Cash.L.HRules.hyperLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                have q10 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normNat (Obj.El q2) q8 2) (@Cash.Proof.normAtom (Obj.El q2) q8 (hlog 2))
                                let q11 : (Obj.El q2) := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps
                                have q12 := @Cash.Proof.cLeaf (Obj.El q2) q8 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                let q13 := Cash.Proof.pre (hlog 2) 1 Cash.Proof.eps
                                have q14 := @Cash.Proof.azr (Obj.El q2) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13)
                                have q15 := Cash.L.linkSame _ _ _ _ q10 q9 (Cash.Proof.left1 _ _ _ _ _ q12 q14)
                                let q17 := Cash.Proof.pre q5 1 q13
                                let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
                                let q19 := Cash.Proof.pre q5 1 q11
                                let q20 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
                                let q21 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) q18) q20
                                have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q8 q13) rfl
                                have q23 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q8 q13)
                                have q24 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q23 rfl
                                have q25 := Cash.Proof.mulL _ _ _ _ _ _ q22 q24 (@Cash.Proof.aj _ _ _ q18)
                                have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q8 q11) rfl
                                have q27 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q8 q11)
                                have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                                have q29 := Cash.Proof.mulL _ _ _ _ _ _ q26 q28 (@Cash.Proof.ajs _ _ _ _)
                                have q30 := Cash.Proof.mulR _ _ _ _ _ _ q25 q29 (@Cash.Proof.aj _ _ _ q20)
                                have q32 := fun (q16 : Cash.L.D q21 3) => Cash.L.Product.conflict _ _ _ q30 _ 4 _ (@Cash.L.topD _ _ _) (@Cash.L.packD _ q8 _ _ q15) q16 rfl
                                have q33 := @Cash.L.unpackD (Obj.El q2) q8 q21 Cash.Proof.Kind.eq (Cash.L.refute _ _ q32)
                                have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q13) rfl
                                have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q17) rfl
                                have q36 := Cash.Proof.mulL _ _ _ _ _ _ q34 q35 (@Cash.Proof.aj _ _ _ _)
                                have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q19) rfl
                                have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q11) rfl
                                have q39 := Cash.Proof.mulL _ _ _ _ _ _ q37 q38 (@Cash.Proof.aj _ _ _ _)
                                let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                                let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
                                let q42 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
                                let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                let q44 := Cash.Proof.node q42 q43
                                have q45 := @Cash.Proof.aj (Obj.El q2) q8 (Cash.Proof.node q40 q41) q44
                                have q46 := Cash.Proof.heqMul _ _ _ q33 (Cash.Proof.mulL _ _ _ _ _ _ q36 q39 q45)
                                have q47 := Cash.L.linkSame _ _ _ _ (@Cash.L.linkGiven _ _ _ _ _ _ (@Eq.trans _ _ _ _ (@Cash.NSARules.nat_num 2 q3) (@Cash.Proof.normNat (Obj.El q2) q8 2)) (@Cash.Proof.normAtom _ _ _)) q9
                                  (@Cash.Proof.left1 _ _ _ _ q43 _ _ q12 (@Cash.Proof.azr _ _ _))
                                let q48 : (Hy ℝ) := hnatCast 2
                                let q49 := Cash.Proof.pre (hlog q48) 1 Cash.Proof.eps
                                have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q49) rfl
                                have q51 := Cash.Proof.mulL _ _ _ _ _ _ q50 q38 (@Cash.Proof.aj _ _ _ q43)
                                have q52 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q47)) q51
                                let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ q49
                                let q54 := Cash.Proof.node q41 q53
                                have q55 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q8 q41 q53) (@Cash.Proof.aj (Obj.El q2) q8 q40 q54)
                                have q56 := @Cash.Proof.aLeaf (Obj.El q2) q8 q11 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                let q57 := Cash.Proof.leaf ⟨2, 0, 0⟩ q11
                                have q58 := Cash.Proof.left1 _ _ _ _ _ q56 (@Cash.Proof.aj (Obj.El q2) q8 q42 q57)
                                have q59 := @Cash.Proof.aj (Obj.El q2) q8 (Cash.Proof.node q40 q54) (Cash.Proof.node q42 q57)
                                have q60 := Cash.Proof.hadd _ _ _ _ _ q46 q52 (Cash.Proof.both _ _ _ _ _ _ _ q55 q58 q59)
                                have q61 := @Cash.Proof.cLeaf (Obj.El q2) q8 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q62 := @Cash.Proof.right0 (Obj.El q2) _ q40 q54 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) Cash.Proof.z q54 q61 (@Cash.Proof.azl (Obj.El q2) q8 q54)
                                have q63 := @Cash.Proof.aLeaf (Obj.El q2) q8 q11 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q64 := @Cash.Proof.right1 (Obj.El q2) _ q42 q57 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11) q43 q44 q63 (@Cash.Proof.aj (Obj.El q2) q8 q42 q43)
                                have q65 := Cash.Proof.both _ _ _ _ _ _ _ q62 q64 (@Cash.Proof.aj (Obj.El q2) q8 q54 q44)
                                have q66 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.L.unpackD _ _ (@Cash.L.packD _ q8 _ _ q15)) q60 q65
                                let q68 := Cash.Proof.pre q5 1 q49
                                let q69 := Cash.Proof.leaf ⟨1, 0, 0⟩ q68
                                let q70 := Cash.Proof.node (Cash.Proof.node q69 q53) q44
                                have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q8 q49) rfl
                                have q72 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q8 q49)
                                have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q72 rfl
                                let q74 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
                                let q75 := Cash.Proof.leaf ⟨0, 1, 0⟩ q68
                                have q76 := Cash.Proof.mulL _ _ _ _ _ _ q71 q73 (@Cash.Proof.ajs (Obj.El q2) q8 q74 q75)
                                have q77 := Cash.Proof.mulR _ _ _ _ _ _ q76 q29 (@Cash.Proof.aj _ _ _ q20)
                                have q78 := @Cash.Proof.cLeaf (Obj.El q2) q8 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q79 := @Cash.Proof.cLeaf (Obj.El q2) q8 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q80 := @Cash.Proof.both (Obj.El q2) _ q69 q53 q75 q74 Cash.Proof.z Cash.Proof.z Cash.Proof.z q78 q79 (@Cash.Proof.azl (Obj.El q2) q8 Cash.Proof.z)
                                have q81 := @Cash.Proof.cLeaf (Obj.El q2) q8 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q82 := @Cash.Proof.cLeaf (Obj.El q2) q8 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q83 := Cash.Proof.both _ _ _ _ _ _ _ q81 q82 (@Cash.Proof.azl (Obj.El q2) q8 Cash.Proof.z)
                                have q84 := Cash.Proof.both _ _ _ _ _ _ _ q80 q83 (@Cash.Proof.azl (Obj.El q2) q8 Cash.Proof.z)
                                have q86 := fun (q67 : Cash.L.D q70 3) => Cash.L.Product.conflict _ _ _ q77 _ 4 3 (@Cash.L.topD _ _ _) (Cash.L.packD _ _ q47) (Cash.L.negD _ _ _ q84 q67) rfl
                                have q87 := @Cash.L.unpackD (Obj.El q2) q8 q70 Cash.Proof.Kind.eq (Cash.L.refute _ _ q86)
                                have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q68) (@Eq.refl Bool true)
                                have q89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q49) rfl
                                have q90 := @Cash.Proof.mulL (Obj.El q2) _ q69 q53 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q75 q74 (Cash.Proof.node q75 q74) q88 q89 (@Cash.Proof.aj (Obj.El q2) q8 q75 q74)
                                have q91 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q19) rfl
                                have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q11) rfl
                                have q93 := Cash.Proof.mulL _ _ _ _ _ _ q91 q92 (@Cash.Proof.aj _ _ _ _)
                                have q94 := @Cash.Proof.aj (Obj.El q2) q8 (Cash.Proof.node q75 q74) q20
                                have q95 := Cash.Proof.heqMul _ _ _ q87 (Cash.Proof.mulL _ _ _ _ _ _ q90 q93 q94)
                                have q96 := @Cash.Proof.normAtom (Obj.El q2) q8 (hlog (q48 ^ J) :)
                                have q97 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q8 (q48 ^ J :)) q96
                                have q98 := Cash.L.linkGiven _ _ _ (@Eq.trans _ _ _ _ (@Cash.NSARules.nat_hpow _ J) (@Cash.Proof.normAtom (Obj.El q2) q8 (q48 ^ J :))) (@Cash.Proof.normAtom (Obj.El q2) q8 q4)
                                let q99 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                have q100 := @Cash.Proof.cLeaf (Obj.El q2) q8 q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                let q101 := Cash.Proof.pre (hlog (q48 ^ J)) 1 Cash.Proof.eps
                                let q102 := Cash.Proof.leaf ⟨1, 0, 0⟩ q101
                                have q103 := Cash.Proof.left0 _ _ _ _ _ q100 (@Cash.Proof.azl (Obj.El q2) q8 q102)
                                have q104 := Cash.L.packD _ _ (Cash.L.linkSame _ _ _ _ q97 q98 q103)
                                have q105 := @Cash.Proof.cLeaf (Obj.El q2) q8 q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                let q106 := Cash.Proof.leaf ⟨0, 1, 0⟩ q99
                                let q107 := Cash.Proof.leaf ⟨1, 0, 0⟩ q99
                                let q108 := Cash.Proof.leaf ⟨0, 1, 0⟩ q101
                                have q109 := @Cash.Proof.both (Obj.El q2) _ q106 q102 q107 q108 Cash.Proof.z Cash.Proof.z Cash.Proof.z q100 q105 (@Cash.Proof.azl (Obj.El q2) q8 Cash.Proof.z)
                                have q110 := @Cash.L.unpackD (Obj.El q2) q8 (Cash.Proof.node q107 q108) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q109 q104)
                                have q111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q99) rfl
                                have q112 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q8 q101) (@Eq.refl Bool true)
                                have q113 := @Cash.Proof.mulL (Obj.El q2) _ q107 q108 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q106 q102 (Cash.Proof.node q106 q102) q111 q112 (@Cash.Proof.aj (Obj.El q2) q8 q106 q102)
                                have q114 := And.right (And.right (Cash.L.HRules.hnpow q48 J))
                                have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
                                have q116 := @Cash.Proof.normMul (Obj.El q2) _ q5 (hlog q48) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 1 Cash.Proof.eps)) q74 q69 (@Cash.Proof.normAtom (Obj.El q2) q8 q5) (@Cash.Proof.normAtom
                                  (Obj.El q2) q8 (hlog q48)) q115
                                have q117 := Cash.Proof.normSub _ _ _ _ _ q116 (Cash.Proof.normNeg _ _ _ q96 q105) (@Cash.Proof.aj (Obj.El q2) q8 q69 q108)
                                have q118 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q117 (And.right q114)
                                have q119 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q110 q113) (Cash.L.unpackD _ _ (Cash.L.packD _ _ q118)) (@Cash.Proof.right1 _ _ q69 q108 _ q106 _
                                  (@Cash.Proof.left1 _ _ q106 q102 q108 _ q106 q105 (@Cash.Proof.azr _ _ q106)) (@Cash.Proof.aj _ _ q69 q106))
                                have q120 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q95 q119 (@Cash.Proof.both _ _ _ q20 q69 q106 q74 _ _ (@Cash.Proof.left0 _ _ q75 q74 q69 _ q74 (@Cash.Proof.cLeaf _ _ q68 _ _ (@Eq.refl Bool true))
                                  (@Cash.Proof.azl _ _ q74)) (@Cash.Proof.left1 _ _ _ _ q106 _ _ (@Cash.Proof.aj _ _ _ q106) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ q74 _))
                                have q121 := @Cash.Proof.left1 (Obj.El q2) _ q41 q53 q74 Cash.Proof.z q41 q79 (@Cash.Proof.azr (Obj.El q2) q8 q41)
                                have q122 := @Cash.Proof.right0 (Obj.El q2) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q11) q106 q43 Cash.Proof.z q106 q82 (@Cash.Proof.azl (Obj.El q2) q8 q106)
                                have q123 := Cash.Proof.both _ _ _ _ _ _ _ q81 q122 (@Cash.Proof.azl (Obj.El q2) q8 q106)
                                have q124 := Cash.Proof.both _ _ _ _ _ _ _ q121 q123 (@Cash.Proof.aj (Obj.El q2) q8 q41 q106)
                                have q125 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q66 q120 q124
                                have q128 := @Cash.Proof.cLeaf (Obj.El q2) q8 q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q129 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q8 q4) q128
                                have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                                have q131 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q8 q5) (@Cash.Proof.normAtom (Obj.El q2) q8 (hlog 2)) q130
                                have q132 := Cash.Proof.normSub _ _ _ _ _ q131 q129 (@Cash.Proof.aj (Obj.El q2) q8 q41 q106)
                                have q133 := fun (q127 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q6) => Cash.Proof.certify _ _ _ _ q132 q127
                                have q135 := @Cash.Proof.cLeaf (Obj.El q2) q8 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q136 := @Cash.Proof.normSub (Obj.El q2) _ q4 q6 q107 q18 (Cash.Proof.node q18 q107) (@Cash.Proof.normAtom (Obj.El q2) q8 q4) (Cash.Proof.normNeg _ _ _ q131 q135) (@Cash.Proof.ajs (Obj.El q2) q8 q107 q18)
                                have q137 := fun (q134 : Cash.Proof.cmp Cash.Proof.Kind.gt q6 q4) => Cash.Proof.certify _ _ _ _ q136 q134
                                have q141 := fun (q1 : ¬q4 = q6) => have q139 := (fun (q126 : Cash.L.D (Cash.Proof.node q41 q106) 4) => Cash.L.orClash _ _ _ _ (Or.imp q133 q137 (Cash.Proof.neCases _ _ _ q1)) (@Cash.L.weaken _ _ _ 4 6
                                  (@Eq.refl Bool true) q126) (@Cash.L.negD _ _ _ _ 5 (@Cash.Proof.both _ _ q41 q106 q18 q107 _ _ _ q135 q100 (@Cash.Proof.azl (Obj.El q2) q8 Cash.Proof.z)) (@Cash.L.weaken _ _ _ 4 5
                                  (@Eq.refl Bool true) q126)) :); have q140 := (Cash.L.intersect _ 4 _ (Cash.L.packD _ Cash.Proof.Kind.eq q125) (Cash.L.refute _ _ q139) :); (Cash.L.botD _ q140 :)
                                exact Classical.byContradiction q141))

theorem logH : 0 < H ∧ hlog H = (J : ℝˢ)^4 * hlog M := by
  have := logM.1
  unfold H; constructor <;> (first
                             | (set_option backward.isDefEq.respectTransparency false in
                                let q2 : (Hy ℝ) := hnatCast M
                                let q3 := J ^ 4
                                have q4 := And.left (And.right (Cash.NSARules.hyper_powFacts q2 q3))
                                have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q7 : (Cash.Proof.Setup (Hy ℝ)) := { f := instFieldHy, o := instLinearOrderHy, h := q6 }
                                let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (q2 ^ q3) 1 Cash.Proof.eps)
                                have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Hy ℝ) q7) (@Cash.Proof.azl (Hy ℝ) q7 Cash.Proof.z)
                                have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q7 (q2 ^ q3 :)) q12 (@Cash.Proof.azr (Hy ℝ) q7 q10)
                                have q18 := @Cash.Proof.cLeaf (Hy ℝ) q7 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q7 q2) q18
                                have q20 := @Cash.Proof.azl (Hy ℝ) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Hy ℝ) q7) q19 q20
                                have q23 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ q2 _ _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q7 q2) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero (Hy ℝ) q7) (@Cash.Proof.azl
                                  (Hy ℝ) q7 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) this
                                have q24 := Cash.L.negD _ _ _ q18 (Cash.L.weaken _ 1 5 rfl (Cash.L.packD _ _ q23))
                                have q26 := fun (q17 : q2 < 0) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q21 q17 :); have q25 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q22) q24 :); (Cash.L.botD _ q25 :)
                                have q28 := fun (q9 : Cash.L.D q10 2) => have q16 := (fun (q11 : (0 ≤ q2 ^ q3 :)) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 q11 :); (Cash.L.botD _ (Cash.L.intersect _ 5 _
                                  (Cash.L.packD _ _ q14) q9) :) :); (Or.elim (And.left (Cash.NSARules.hyper_powFacts q2 q3)) q16 q26 :)
                                have q29 := @Cash.Proof.cLeaf (Hy ℝ) q7 (Cash.Proof.pre (q2 ^ q3) 1 Cash.Proof.eps :) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q7 (q2 ^ q3 :)) q29
                                have q31 := @Cash.Proof.azl (Hy ℝ) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (q2 ^ q3) 1 Cash.Proof.eps) :)
                                have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Hy ℝ) q7) q30 q31
                                have q34 := @Cash.Proof.cLeaf (Hy ℝ) q7 (Cash.Proof.pre (q2 ^ q3) 1 Cash.Proof.eps :) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q41 := fun (q38 : q2 ≤ 0) => have q39 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 q38 :); have q40 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q39) (Cash.L.negD _ _ 1 q18
                                  (Cash.L.packD _ _ q23)) :); (Cash.L.botD _ q40 :)
                                have q42 := fun (q1 : (¬0 < q2 ^ q3 :)) => have q33 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 (Cash.Proof.negLT _ _ _ q1) :); have q35 := (Cash.L.intersect _ _ 6 (Cash.L.refute _ _ q28)
                                  (Cash.L.negD _ _ 5 q34 (Cash.L.packD _ _ q33)) :); have q37 := (fun (q5 : (0 < q2 ^ q3 :)) => have q8 := (@Cash.Proof.certify _ q7 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _
                                  (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) q5 :); have q36 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q8)
                                  (@Cash.L.weaken (Hy ℝ) _ q10 4 6 rfl q35) :); (Cash.L.botD _ q36 :) :); (Or.elim q4 q37 q41 :)
                                exact Classical.byContradiction q42)
                             | (set_option backward.isDefEq.respectTransparency false in
                                let q2 := hlog (hnatCast M ^ J ^ 4)
                                let q3 := hnatCast J ^ 4 * hlog (hnatCast M)
                                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q6 : (Cash.Proof.Setup (Obj.El (fixed ℝ))) := { f := instFieldHy, o := instLinearOrderHy, h := q5 }
                                have q7 := @Cash.Proof.epsL (Obj.El (fixed ℝ)) q6 Cash.Proof.eps
                                have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB (hnatCast J) _ _ _ 1 1 q7) rfl
                                have q9 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) q8
                                have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB (hnatCast J) _ _ _ 2 2 q7) rfl
                                have q11 := @Cash.Proof.normAtom (Obj.El (fixed ℝ)) q6 (hlog (hnatCast M))
                                have q12 := @Cash.Proof.epsL (Obj.El (fixed ℝ)) q6 (Cash.Proof.pre (hlog (hnatCast M)) 1 Cash.Proof.eps)
                                have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (hnatCast J) _ _ _ 4 q12) rfl
                                have q14 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q9 q10) q11 q13
                                have q15 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q6 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El (fixed ℝ)) q6 q2) q15
                                have q17 := @Cash.Proof.aj (Obj.El (fixed ℝ)) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (hnatCast J) 4 (Cash.Proof.pre (hlog (hnatCast M)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                  (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                have q19 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q3) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q14 q16 q17) q4
                                have q21 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) q6 (Cash.Proof.pre (hnatCast J) 4 (Cash.Proof.pre (hlog (hnatCast M)) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q22 := @Cash.Proof.ajs (Obj.El (fixed ℝ)) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hnatCast J) 4 (Cash.Proof.pre (hlog
                                  (hnatCast M)) 1 Cash.Proof.eps)))
                                have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El (fixed ℝ)) q6 q2) (Cash.Proof.normNeg _ _ _ q14 q21) q22
                                have q24 := fun (q20 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 q2) => Cash.Proof.certify _ _ _ _ q23 q20
                                have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normMul _ _ _ _ _ _ _ (@Eq.trans _ _ _ _ (@Cash.NSARules.nat_pow J _) (Cash.Proof.powDouble _ _ _ _ q9 q10)) q11 q13) q16 q17
                                have q26 := And.right (Cash.L.HRules.hnpow (hnatCast M) (J ^ 4 :))
                                have q27 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q25 (And.right (And.right q26))
                                have q29 := fun (q1 : ¬q2 = q3) => Cash.L.orClash _ _ _ _ (Or.imp q19 q24 (Cash.Proof.neCases _ _ _ q1)) (Cash.L.weaken _ 4 6 rfl (Cash.L.packD _ _ q27)) (@Cash.L.negD _ _ _ _ 5
                                  (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q21 (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _)) (@Cash.L.weaken _ _ _ 4 5 rfl (Cash.L.packD _ _ q27)))
                                exact Classical.byContradiction q29))

set_option maxHeartbeats 4000000 in
theorem large : Q 2000000000 ≤ (M : ℝˢ) ∧ (M : ℝˢ) ≤ H := by
  constructor
  · have a : 1 ≤ Q 2000000000 := by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := Q 2000000000
                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                     have q5 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) q2) (Tropic.fork q4 1 (fun h => q2) fun h => Tropic.Step.one q4) }) 0
                                       (Tropic.Op.sub q4 (Tropic.Step.one q4) q2) 7 rfl rfl
                                     have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) q2) (Tropic.fork q4 1 (fun h => q2) fun h => Tropic.Step.one q4) }) 1 q2 7 rfl rfl
                                     have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) q2) (Tropic.fork q4 1 (fun h => q2) fun h => Tropic.Step.one q4) }) 2
                                       (Tropic.Step.one q4) 7 rfl rfl
                                     have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q4 (Tropic.Step.one q4) q2)
                                     have q9 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q8)
                                     have q10 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) q2 (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                     have q16 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) q2) (Tropic.fork q4 1 (fun h => q2) fun h => Tropic.Step.one q4) }) (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))
                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 7 1))) 1))) 7 rfl rfl
                                     have q17 := @Iff.mp (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@And.left _ _ (@Q_large _))
                                     have q19 := fun (q1 : ¬1 ≤ q2) => have q13 := (fun (q11 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (Tropic.Step.one q4) q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q2)
                                       (@Tropic.Step.sign_cover q4 _ q11)) :); have q14 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q5 (Classical.byContradiction q13) :); have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q7 q10) (Tropic.Pack.spot (Nat.pow 7 0)) q14 :);
                                       (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) q2) (Tropic.fork q4 1 (fun h => q2) fun h => Tropic.Step.one q4) }) true q2 true
                                          (Tropic.Pack.spot (Nat.pow 7 1)) q6 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Lin.plus _ _ _ _ _ q9 _ q15) 0 q16 q17 :)
                                     exact Classical.byContradiction q19)
    have b : hlog (Q 2000000000) ≤ (J : ℝˢ)/2 := by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 := hlog (Q 2000000000)
                                                     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     let q4 : (Hy ℝ) := hnatCast J / 2
                                                     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                     let q8 := Tropic.Step.one q7
                                                     have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
                                                     let q11 := Q 0
                                                     let q12 := Tropic.Mag.join q7 q11 q2
                                                     let q13 := Q 510000000
                                                     let q14 : (Hy ℝ) := hnatCast N0 ^ 6
                                                     let q15 : (Hy ℝ) := hnatCast Geo.n
                                                     let q16 := q15 ^ 128
                                                     let q17 : (Tropic.Basis q7) := { base := 6414355, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q13) (Tropic.fork q7 2 (fun h =>
                                                                                        Tropic.Step.cost q7 q2) fun h => q2)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => hnatCast N0) fun h => q14) (Tropic.fork q7 6 (fun h => q15) fun h =>
                                                                                        q16))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => q15 ^ 1048576) fun h => q11) (Tropic.fork q7 10 (fun h =>
                                                       Tropic.Step.cost q7 q11) fun h => Tropic.Op.sub q7 (hnatCast N0) q16)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => Tropic.Op.sub q7 (q15 ^ 1048576) q13) fun h => q4)
                                                       (Tropic.fork q7 14 (fun h => hnatCast J) (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 q2 q4) fun h => Tropic.Op.sub q7 (hnatCast J) q14)))) }
                                                     have q18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q17 0 q8 6414355 rfl rfl)
                                                     have q19 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q18) 3
                                                     have q20 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q12)
                                                     have q21 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q17 2 _ 6414355 rfl rfl) q20
                                                     have q22 := Tropic.Mag.plus _ _ _ _ q19 _ (Tropic.Mag.times _ _ _ _ q21 4096)
                                                     let q24 := Tropic.Step.zero q7
                                                     have q26 := fun (q23 : Tropic.Good q7 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q7 true true q2) (Tropic.Op.ltNot q7 q24 q2) (@And.left _ _ (@logQ_large _))
                                                       (Tropic.Step.of_zero q7 q2 true q23)
                                                     let q27 := Tropic.Step.two q7
                                                     have q28 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q7 q17 3 q2 6414355 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 2 _ 6414355 rfl rfl) (Tropic.Step.cost_lb q7 q2) q26
                                                       (Tropic.Mag.twoMark q7 q12)
                                                     have q29 := Tropic.spot_intro q7 q17 4 (hnatCast N0) 6414355 rfl rfl
                                                     have q31 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 11 _ 6414355 rfl rfl) q16 _
                                                       (Tropic.spot_intro q7 q17 7 q16 6414355 rfl rfl) _ _ q29 (@Tropic.Op.subRow q7 _ q16)))
                                                     have q32 := Tropic.spot_intro q7 q17 11 (Tropic.Op.sub q7 (hnatCast N0) q16) 6414355 rfl rfl
                                                     have q33 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q16) Geo.N0_trigger)
                                                     have q38 := fun (q35 : Tropic.Good q7 true true q16) => have q36 := (Tropic.Step.of_zero q7 q15 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q15 q16 127 rfl)
                                                       (@Tropic.Step.sign_zero q7 q16 (@Tropic.Step.pow_even q7 q15 q16 64 rfl) q35)) :);
                                                       (@Iff.mp (0 < q15) (¬Tropic.Good q7 true true q15) (Tropic.Op.ltNot q7 q24 q15) (@And.left _ _ Geo.n_trigger) q36 :)
                                                     have q40 := fun (q30 : ¬Tropic.Cmp q7 q27 q16 (hnatCast N0)) => have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414355 4)))
                                                       (Tropic.Lin.ofSmall _ _ true _ true _ _ q29 q30) (Tropic.Pack.spot (Nat.pow 6414355 11)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q32 q33) :);
                                                       (Tropic.Lin.finish q7 q17 true q16 true (Tropic.Pack.spot (Nat.pow 6414355 7)) (Tropic.spot_intro q7 q17 7 q16 6414355 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6414355 11)) (Tropic.Pack.spot (Nat.pow 6414355 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414355 4))))) (Tropic.Pack.plus
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414355 4))) (Tropic.Pack.spot (Nat.pow 6414355 11)))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q34) 0
                                                          (@Tropic.checked q7 q17 _ 6414355 rfl rfl) q38 :)
                                                     have q44 := fun (q41 : Tropic.Good q7 false false q16) => have q42 := (Tropic.Step.of_zero q7 q15 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q15 q16 127 rfl) q41) :);
                                                       (@Iff.mp (0 < q15) (¬Tropic.Good q7 true true q15) (Tropic.Op.ltNot q7 q24 q15) (@And.left _ _ Geo.n_trigger) q42 :)
                                                     have q45 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q44
                                                     have q46 := Tropic.Mag.ofPow _ _ _ _ q29 _ _ (Tropic.spot_intro q7 q17 5 q14 6414355 rfl rfl) _ rfl q45
                                                     have q47 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q46)
                                                     have q50 := fun (q48 : Tropic.Good q7 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q7 true true q15) (Tropic.Op.ltNot q7 q24 q15) (@And.left _ _ Geo.n_trigger)
                                                       (Tropic.Step.of_zero q7 q15 true q48)
                                                     have q51 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q17 6 q15 6414355 rfl rfl) _ _ (Tropic.spot_intro q7 q17 7 q16 6414355 rfl rfl) _ rfl q50
                                                     have q52 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q51)
                                                     have q53 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q47 4096) _ (Tropic.Mag.times _ _ _ _ q52 24576)
                                                     have q54 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q28 4096) _ q53
                                                     have q55 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q7 q17 q12 _ (@Tropic.Mag.ofPow q7 q17 q15 _ (Tropic.spot_intro q7 q17 6 q15 6414355 rfl rfl) _ _
                                                       (@Tropic.spot_intro q7 q17 8 _ 6414355 rfl rfl) 1048576 rfl q50)) 3
                                                     have q56 := @Nat.le_of_ble_eq_true (Nat.succ 0) 510000000 rfl
                                                     have q57 := @Iff.mp _ (¬Tropic.Cmp q7 q11 q13 q8) (@Iff.refl _) (Q_gap q56)
                                                     have q58 := Tropic.Mag.strong _ _ q12 _ _ _ (Tropic.spot_intro q7 q17 0 q8 6414355 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q13 6414355 rfl rfl) q57 q10
                                                     have q59 := Tropic.Mag.plus _ _ _ _ q55 _ (Tropic.Mag.times _ _ _ _ q58 2)
                                                     have q60 := Tropic.spot_intro q7 q17 8 (q15 ^ 1048576 :) 6414355 rfl rfl
                                                     have q62 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 12 _ 6414355 rfl rfl) q13 _
                                                       (Tropic.spot_intro q7 q17 1 q13 6414355 rfl rfl) _ _ q60 (@Tropic.Op.subRow q7 _ q13)))
                                                     have q63 := Tropic.spot_intro q7 q17 12 (Tropic.Op.sub q7 (q15 ^ 1048576) q13 :) 6414355 rfl rfl
                                                     have q64 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q13) (@And.right _ _ Geo.n_trigger))
                                                     have q67 := fun (q61 : (¬Tropic.Cmp q7 q27 q13 (q15 ^ 1048576) :)) => have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414355 8)))
                                                       (Tropic.Lin.ofSmall _ _ true _ true _ _ q60 q61) (Tropic.Pack.spot (Nat.pow 6414355 12)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q63 q64) :);
                                                       (Tropic.Lin.finish q7 q17 true q13 true (Tropic.Pack.spot (Nat.pow 6414355 1)) (Tropic.spot_intro q7 q17 1 q13 6414355 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6414355 12)) (Tropic.Pack.spot (Nat.pow 6414355 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414355 8))))) (Tropic.Pack.plus
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414355 8))) (Tropic.Pack.spot (Nat.pow 6414355 12)))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q65) 0 (@Tropic.checked q7 q17 _ 6414355 rfl rfl)
                                                          (@Iff.mp _ _ (@Tropic.Op.ltNot q7 q24 q13) (@And.left _ _ (@Q_large _))) :)
                                                     have q68 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 1 q13 6414355 rfl rfl) _ _ q60 (Classical.byContradiction q67) (Tropic.Step.cmp_z _ _ _ _ q57)
                                                       (Tropic.Mag.twoMark q7 q12)
                                                     have q70 := Tropic.spot_intro q7 q17 14 (hnatCast J) 6414355 rfl rfl
                                                     have q71 := Tropic.Op.flipMul q7 (hnatCast J) (Tropic.Op.inv q7 2) q4 (Tropic.Op.divRow q7 (hnatCast J) 2)
                                                     have q72 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                                                     have q73 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q17 13 q4 6414355 rfl rfl) _ _ q70 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q71 q72)
                                                     have q74 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 15 _ 6414355 rfl rfl) q4 _
                                                       (Tropic.spot_intro q7 q17 13 q4 6414355 rfl rfl) q2 _ (Tropic.spot_intro q7 q17 3 q2 6414355 rfl rfl) (@Tropic.Op.subRow q7 q2 q4))) 2
                                                     have q75 := Tropic.Lin.rzPlus _ _ _ q74 _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 16 _ 6414355 rfl rfl) q14 _
                                                       (Tropic.spot_intro q7 q17 5 q14 6414355 rfl rfl) _ _ q70 (@Tropic.Op.subRow q7 _ q14)))
                                                     have q76 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q73 _ q75)
                                                     have q84 := Tropic.spot_intro q7 q17 16 (Tropic.Op.sub q7 (hnatCast J) q14) 6414355 rfl rfl
                                                     have q85 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q14) jtr)
                                                     have q90 := fun (q88 : Tropic.Good q7 true true q14) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q44 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q14 5 rfl)
                                                       (@Tropic.Step.sign_zero q7 q14 (@Tropic.Step.pow_even q7 _ q14 3 rfl) q88))
                                                     have q95 := fun (q93 : Tropic.Good q7 false false q14) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q44 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q14 5 rfl) q93)
                                                     have q100 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6414355 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414355 0)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6414355 0)) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414355 2))) 4096))
                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6414355 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414355 3)))) 4096) (Tropic.Pack.plus
                                                       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6414355 4)) 6) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414355 5))))) 4096)
                                                       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6414355 6)) 128) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 6414355 7))))) 24576)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6414355 6)) 1048576)
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414355 8)))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6414355 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 6414355 0)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6414355 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414355 1)))) 3)
                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6414355 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414355 7)))) 24576) (Tropic.Pack.times
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6414355 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414355 5)))) 4096)))))) 6414355 rfl rfl
                                                     have q102 := @Iff.mp _ (¬Tropic.Cmp q7 q2 q11 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@logQ_large _)))
                                                     have q103 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q12)
                                                     have q104 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q17 10 _ 6414355 rfl rfl) q103
                                                     have q107 := fun (q105 : Tropic.Good q7 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q7 true true q11) (Tropic.Op.ltNot q7 q24 q11) (@And.left _ _ (@Q_large _))
                                                       (Tropic.Step.of_zero q7 q11 true q105)
                                                     have q108 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q7 q17 9 q11 6414355 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 10 _ 6414355 rfl rfl) (Tropic.Step.cost_lb q7 q11) q107
                                                       (Tropic.Mag.twoMark q7 q12)
                                                     have q109 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q18) _ (Tropic.Mag.plus _ _ _ _ q104 _ q108)
                                                     have q110 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q8 6414355 rfl rfl) _ _ (Tropic.spot_intro q7 q17 9 q11 6414355 rfl rfl) q102 q10 _ q109
                                                       (@Tropic.checked q7 q17 _ 6414355 rfl rfl)
                                                     have q112 := fun (q1 : ¬q2 ≤ q4) => have q81 := (fun (q79 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q2 q4)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q2 q4)
                                                       (@Tropic.Step.sign_cover q7 _ q79)) :); have q82 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q7 q17 15 _ 6414355 rfl rfl) (Classical.byContradiction q81) :);
                                                       have q83 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 6414355 15)) q82 2 :); have q86 := (Tropic.Lin.plus _ _ _ _ _ q83 (Tropic.Pack.spot (Nat.pow 6414355 16))
                                                       (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q84 q85) :); have q92 := (fun (q69 : ¬Tropic.Cmp q7 q27 q14 q2) => have q77 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                       (Tropic.spot_intro q7 q17 3 q2 6414355 rfl rfl) q69 :); have q78 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414355 3))) q77 2 :);
                                                       have q87 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q76 _ q78) _ q86 :); (Tropic.Lin.finish q7 q17 true q14 true (Tropic.Pack.spot (Nat.pow 6414355 5))
                                                       (Tropic.spot_intro q7 q17 5 q14 6414355 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6414355 13)) 2)
                                                       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6414355 14)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 6414355 15)) (Tropic.Pack.spot (Nat.pow 6414355 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414355 3))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6414355 16)) (Tropic.Pack.spot (Nat.pow 6414355 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414355 14))))))) (Tropic.Pack.times
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6414355 3))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6414355 15)) 2) (Tropic.Pack.spot
                                                       (Nat.pow 6414355 16)))) q87 0 (@Tropic.checked q7 q17 _ 6414355 rfl rfl) q90 :) :); have q96 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 5 q14 6414355 rfl rfl) _ _
                                                       (Tropic.spot_intro q7 q17 3 q2 6414355 rfl rfl) (Classical.byContradiction q92) q95 (Tropic.Mag.twoMark q7 q12) :); have q97 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q17 q12 _
                                                       (@Tropic.Mag.weak q7 q17 q12 q27 q16 _ (Tropic.spot_intro q7 q17 7 q16 6414355 rfl rfl) _ _ q29 (Classical.byContradiction q40) q44 (Tropic.Mag.twoMark q7 q12)) 24576) _
                                                       (Tropic.Mag.times _ _ _ _ q96 4096) :); have q98 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q68 3) _ q97 :); have q99 := (Tropic.Mag.plus _ _ _ _
                                                       (Tropic.Mag.plus _ _ _ _ q22 _ q54) _ (Tropic.Mag.plus _ _ _ _ q59 _ q98) :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q8 6414355 rfl rfl) _ _
                                                       (Tropic.spot_intro q7 q17 1 q13 6414355 rfl rfl) q57 q10 _ q99 q100 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q101 q110) :)
                                                     exact Classical.byContradiction q112)
    unfold M
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := fixed ℝ
     let q3 := Q 2000000000
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q6 }
     let q8 := hlog q3
     let q9 : (Hy ℝ) := hnatCast 2
     let q10 := Cash.Proof.pre (hlog q9) 1 Cash.Proof.eps
     let q11 := Cash.Proof.pre q8 1 q10
     let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
     let q13 : (Hy ℝ) := hnatCast J
     let q14 := Cash.Proof.pre q13 1 q10
     let q15 := Cash.Proof.leaf ⟨0, 1, 1⟩ q14
     have q16 := Cash.Proof.preL q13 _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q7 q10)
     have q17 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q16 rfl
     have q18 := Cash.Proof.preL q8 _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q7 q10)
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
     have q20 := Cash.Proof.mulL _ _ _ _ _ _ q19 q17 (@Cash.Proof.aj (Obj.El q2) q7 q12 q15)
     have q21 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps) rfl
     have q22 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat (Obj.El q2) q7 2) q21
     let q23 := Cash.Proof.pre q13 1 Cash.Proof.eps
     have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q23) rfl
     have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q13) q22 q24
     have q26 := Eq.trans (@Cash.Rules.div_rule (Obj.El q2) q7 q13 2) q25
     let q27 := Cash.Proof.pre q8 1 Cash.Proof.eps
     have q28 := @Cash.Proof.cLeaf (Obj.El q2) q7 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q8) q28
     let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
     have q31 := @Cash.Proof.ajs (Obj.El q2) q7 (Cash.Proof.leaf ⟨1, 0, 1⟩ q23) q30
     have q32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q26 q29 q31) b
     have q33 := @Cash.Proof.cLeaf (Obj.El q2) q7 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q34 := @Cash.Proof.cLeaf (Obj.El q2) q7 q23 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
     have q36 := @Cash.Proof.both (Obj.El q2) _ q30 (Cash.Proof.leaf ⟨1, 0, 1⟩ q23) q35 (Cash.Proof.leaf ⟨0, 1, 1⟩ q23) Cash.Proof.z Cash.Proof.z Cash.Proof.z q33 q34 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
     have q37 := @Cash.Proof.hpos (Obj.El q2) q7 (⟨100000000, 0, 69314718⟩) rfl
     have q38 := @Cash.L.linkAtom (Obj.El q2) q7 Cash.L.HRules.hyperLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
     let q39 : (Obj.El q2) := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps
     have q40 := @Cash.Proof.cLeaf (Obj.El q2) q7 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q41 := @Cash.Proof.azr (Obj.El q2) q7 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
     have q42 := Cash.L.log2Upper _ _ q38 (Cash.Proof.left1 _ _ _ _ _ q40 q41)
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps) rfl
     have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q39) rfl
     have q45 := Cash.Proof.mulL _ _ _ _ _ _ q43 q44 (@Cash.Proof.aj _ _ _ _)
     have q46 := Cash.L.posScaleD _ _ _ 1 q37 q45 (Cash.L.packD _ _ q42)
     have q47 := @Cash.L.unpackD (Obj.El q2) q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ q39)) Cash.Proof.Kind.gt q46
     have q48 := @Cash.Proof.hpos (Obj.El q2) q7 (⟨2402265100367121, 0, 49999999⟩) rfl
     have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨2402265100367121, 0, 49999999⟩) (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps) rfl
     have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨0, 69314718, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q39) rfl
     have q51 := Cash.Proof.mulL _ _ _ _ _ _ q49 q50 (@Cash.Proof.aj _ _ _ _)
     have q52 := Cash.L.linkSame _ _ _ _ (@Cash.L.linkGiven _ _ _ q9 _ _ (@Eq.trans _ q9 _ _ (@Cash.NSARules.nat_num 2 q4) (@Cash.Proof.normNat (Obj.El q2) q7 2)) (@Cash.Proof.normAtom _ _ _)) q38 (@Cash.Proof.left1 _ _ _ _ _ _ _ q40
       (@Cash.Proof.azr _ _ _))
     have q53 := @Cash.Proof.aLeaf (Obj.El q2) q7 q39 (⟨0, 69314718, 0⟩) (⟨0, 1, 0⟩) (⟨0, 69314719, 0⟩) rfl
     let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
     have q55 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.leaf ⟨2402265100367121, 0, 49999999⟩ Cash.Proof.eps) q54
     have q56 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node (Cash.Proof.leaf ⟨2402265100367121, 0, 49999999⟩ Cash.Proof.eps) q54) (Cash.Proof.leaf ⟨0, 69314719, 0⟩ q39)
     have q57 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q47 q48 q51) (Cash.L.unpackD _ _ (Cash.L.packD _ _ q52)) (Cash.Proof.both _ _ _ _ _ _ _ q55 q53 q56)
     have q58 := @Cash.Proof.hpos (Obj.El q2) q7 (⟨50000000, 0, 34657358⟩) rfl
     have q59 := @Cash.Proof.cLeaf (Obj.El q2) q7 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
     have q60 := @Cash.Proof.azl (Obj.El q2) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q39)
     have q61 := Cash.L.log2Lower _ _ q38 (Cash.Proof.left0 _ _ _ _ _ q59 q60)
     have q62 := @Cash.Proof.cLeaf (Obj.El q2) q7 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q63 := Cash.Proof.both _ _ _ _ _ _ _ q59 q62 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
     have q64 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps) rfl
     have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q39) rfl
     have q66 := Cash.Proof.mulL _ _ _ _ _ _ q64 q65 (@Cash.Proof.aj _ _ _ _)
     have q67 := Cash.L.posScaleD _ _ _ 2 q58 q66 (Cash.L.negD _ _ 1 q63 (Cash.L.packD _ _ q61))
     have q68 := @Cash.Proof.cLeaf (Obj.El q2) q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q69 := @Cash.Proof.cLeaf (Obj.El q2) q7 q39 (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
     have q70 := Cash.Proof.both _ _ _ _ _ _ _ q68 q69 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
     have q71 := @Cash.L.unpackD (Obj.El q2) q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ q39)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q70 q67)
     have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨0, 2402265100367121, 49999999⟩) (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps) rfl
     have q73 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨69314719, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q39) rfl
     have q74 := Cash.Proof.mulL _ _ _ _ _ _ q72 q73 (@Cash.Proof.aj _ _ _ _)
     have q75 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q57 (Cash.Proof.hmul _ _ _ _ _ q71 q48 q74) (@Cash.Proof.both _ _ _ _ _ _ q54 _ q54 (@Cash.Proof.left0 _ _ _ q54 _ _ q54 (@Cash.Proof.cLeaf _ _ _ _ _ rfl)
       (@Cash.Proof.azl _ _ q54)) (@Cash.Proof.cLeaf _ _ q39 _ _ rfl) (@Cash.Proof.azr _ _ q54))
     have q77 := fun (q5 : Cash.L.D (Cash.Proof.node q12 q15) 1) => Cash.L.Product.conflict _ _ _ q20 6 1 _ (Cash.L.negD _ _ 5 q36 (Cash.L.packD _ _ q32)) (Cash.L.packD _ Cash.Proof.Kind.gt q75) q5 rfl
     have q78 := @Cash.Proof.cLeaf (Obj.El q2) q7 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q79 := @Cash.Proof.cLeaf (Obj.El q2) q7 q14 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q80 := Cash.Proof.both _ _ _ _ _ _ _ q78 q79 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
     let q81 := Cash.Proof.leaf ⟨1, 0, 1⟩ q14
     have q82 := @Cash.L.unpackD (Obj.El q2) q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q11) q81) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q80 (Cash.L.refute _ _ q77))
     let q84 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
     let q85 := Cash.Proof.node q54 q84
     have q89 := @Cash.Proof.cLeaf (Obj.El q2) q7 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q90 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q13) q89
     have q91 := @Cash.Proof.azl (Obj.El q2) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q23)
     have q92 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q7) q90 q91
     let q95 := q9 ^ J
     let q96 := hlog q95
     let q97 := Cash.Proof.pre q96 1 Cash.Proof.eps
     let q98 := Cash.Proof.leaf ⟨1, 0, 0⟩ q97
     have q99 := @Cash.L.linkOne (Obj.El q2) q7 Cash.L.HRules.hyperLaw
     have q100 := Cash.L.packD _ _ (@Cash.Proof.hpos (Obj.El q2) q7 (⟨1, 0, 0⟩) rfl)
     let q102 := Cash.Proof.pre (q9 ^ J) 1 Cash.Proof.eps
     let q103 := Cash.Proof.leaf ⟨0, 1, 0⟩ q102
     have q104 := And.right (And.right (Cash.NSARules.hyper_powFacts q9 J))
     have q110 := Eq.trans (@Cash.NSARules.nat_num _ q4) (@Cash.Proof.normNat (Obj.El q2) q7 2)
     have q111 := @Cash.Proof.cLeaf (Obj.El q2) q7 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q112 := @Cash.Proof.aLeaf (Obj.El q2) q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
     have q113 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Obj.El q2) q7) (Cash.Proof.normNeg _ _ _ q110 q111) q112
     have q115 := Cash.L.negD _ _ _ q68 (Cash.L.weaken _ 1 5 rfl q100)
     have q117 := fun (q109 : q9 < 1) => have q114 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q113 q109 :); have q116 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q114) q115 :); (Cash.L.botD _ q116 :)
     have q118 := fun (q101 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q103) 1) => have q108 := (fun (q105 : 1 ≤ q95) => have q106 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _
       (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normOne _ _) q68) (@Cash.Proof.ajs _ _ _ _)) q105 :); have q107 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q106)
       (@Cash.L.negD _ _ _ _ 1 (@Cash.Proof.both _ _ _ q103 _ _ _ _ _ q68 (@Cash.Proof.cLeaf _ _ q102 _ _ rfl) (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)) q101) :); (Cash.L.botD _ q107 :) :); (Or.elim q104 q108 q117 :)
     have q119 := @Cash.Proof.cLeaf (Obj.El q2) q7 q102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q120 := Cash.Proof.leaf ⟨1, 0, 0⟩ q102
     have q121 := @Cash.Proof.both (Obj.El q2) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q103 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q120 Cash.Proof.z Cash.Proof.z Cash.Proof.z q68 q119 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
     have q123 := fun (q94 : Cash.L.D q98 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven _ _ _ _ _ q98 (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normAtom _ _ q96)) q99 (@Cash.Proof.left0 _ _ _ _ _ _ _
       (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr (Obj.El q2) q7 q98) _ 1 5 _ (@Cash.L.topD _ _ _) q100 (Cash.L.negD _ _ _ q121 (Cash.L.refute _ _ q118)) q94 rfl
     have q124 := @Cash.L.unpackD (Obj.El q2) q7 q98 Cash.Proof.Kind.ge (Cash.L.refute _ _ q123)
     have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q97) rfl
     have q126 := Cash.Proof.hmul _ _ _ _ _ q124 (@Cash.Proof.hpos (Obj.El q2) q7 (⟨2, 0, 0⟩) rfl) q125
     have q127 := @Cash.L.unpackD (Obj.El q2) q7 (Cash.Proof.node q30 (Cash.Proof.leaf ⟨1, 0, 1⟩ q23)) Cash.Proof.Kind.ge (@Cash.L.negD _ _ _ _ 6 (@Cash.Proof.both _ _ q35 _ q30 _ _ _ _ q28 (@Cash.Proof.cLeaf _ _ q23 _ _ rfl)
       (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)) (Cash.L.negD _ _ 5 q36 (Cash.L.packD _ _ q32)))
     have q128 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q27) (@Eq.refl Bool true)
     have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q23) rfl
     let q130 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
     have q131 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.leaf ⟨0, 2, 0⟩ q27) q130
     have q132 := Cash.Proof.hmul _ _ _ _ _ q127 (@Cash.Proof.hpos (Obj.El q2) q7 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q128 q129 q131)
     let q134 := Cash.Proof.leaf ⟨0, 1, 0⟩ q97
     let q135 := Cash.Proof.node q35 q134
     have q136 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 (q9 ^ J :)) (@Cash.Proof.normAtom (Obj.El q2) q7 q96)
     have q137 := Cash.Proof.left0 _ _ _ _ _ q33 (@Cash.Proof.azl (Obj.El q2) q7 q98)
     have q139 := And.left (And.right (Cash.NSARules.hyper_powFacts q9 J))
     have q141 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q7) (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
     have q142 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 (q9 ^ J :)) q141 (@Cash.Proof.azr (Obj.El q2) q7 q120)
     have q147 := @Cash.Proof.azl (Obj.El q2) q7 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
     have q148 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q7) (Cash.Proof.normNeg _ _ _ q110 q111) q147
     have q150 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps) rfl
     have q151 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos (Obj.El q2) q7 (⟨2, 0, 0⟩) rfl) q150 (Cash.L.negD _ _ 1 q68 q100)
     have q153 := fun (q146 : q9 ≤ 0) => have q149 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q148 q146 :); have q152 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q149) q151 :); (Cash.L.botD _ q152 :)
     have q154 := fun (q138 : Cash.L.D q120 6) => have q145 := (fun (q140 : 0 < q95) => have q143 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q142 q140 :); have q144 := (@Cash.L.packD (Obj.El q2) _ q120 Cash.Proof.Kind.gt q143 :);
       (Cash.L.botD _ (Cash.L.intersect _ 1 _ q144 q138) :) :); (Or.elim q139 q145 q153 :)
     have q155 := Eq.trans (Cash.NSARules.nat_hpow 2 J) (@Cash.Proof.normAtom (Obj.El q2) q7 (q9 ^ J :))
     have q156 := @Cash.Proof.cLeaf (Obj.El q2) q7 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q157 := @Cash.Proof.normNeg (Obj.El q2) _ ((hnatCast (2 ^ J) : (Hy ℝ)) :) q120 q103 q155 q156
     let q158 := Cash.Proof.pre q3 1 Cash.Proof.eps
     let q159 := Cash.Proof.leaf ⟨1, 0, 0⟩ q158
     have q160 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q3) q157 (@Cash.Proof.aj (Obj.El q2) q7 q159 q103)
     have q162 := @Cash.Proof.cLeaf (Obj.El q2) q7 q158 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q163 := Cash.Proof.both _ _ _ _ _ _ _ q162 q119 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
     have q164 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q3) (@Cash.Proof.normAtom (Obj.El q2) q7 q8)
     have q165 := @Cash.Proof.cLeaf (Obj.El q2) q7 q158 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q166 := @Cash.Proof.left0 (Obj.El q2) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q158) q120 q159 Cash.Proof.z q120 q165 (@Cash.Proof.azl (Obj.El q2) q7 q120)
     have q167 := @Cash.Proof.cLeaf (Obj.El q2) q7 q97 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q168 := Cash.Proof.both _ _ _ _ _ _ _ q28 q167 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
     have q172 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q27) rfl
     have q173 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q97) rfl
     let q174 := Cash.Proof.leaf ⟨0, 2, 0⟩ q97
     have q175 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ q27) q174
     have q184 := @Cash.Proof.cLeaf (Obj.El q2) q7 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q185 := Cash.Proof.both _ _ _ _ _ _ _ q68 q184 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
     have q191 := @Cash.Proof.cLeaf (Obj.El q2) q7 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q192 := @Cash.Proof.cLeaf (Obj.El q2) q7 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q193 := Cash.Proof.both _ _ _ _ _ _ _ q191 q192 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
     let q194 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
     let q195 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) q194
     have q197 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q10) rfl
     have q198 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q14) rfl
     have q199 := Cash.Proof.mulL _ _ _ _ _ _ q197 q198 (@Cash.Proof.aj _ _ _ _)
     have q201 := @Cash.Proof.hpos (Obj.El q2) q7 (⟨669397125367121, 0, 24999999⟩) rfl
     have q202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨669397125367121, 0, 24999999⟩) (⟨669397125367121, 0, 24999999⟩) (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps) rfl
     have q203 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨669397125367121, 0, 24999999⟩) (⟨0, 38629436, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q39) rfl
     have q204 := Cash.Proof.mulL _ _ _ _ _ _ q202 q203 (@Cash.Proof.aj _ _ _ _)
     let q205 : (Obj.El q2) := Cash.Proof.leaf ⟨669397125367121, 0, 24999999⟩ Cash.Proof.eps
     let q206 := Cash.Proof.leaf ⟨0, 2, 0⟩ q10
     let q207 := Cash.Proof.leaf ⟨0, 38629436, 0⟩ q39
     let q208 := Cash.Proof.leaf ⟨2, 0, 0⟩ q14
     have q209 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q205 q206) (Cash.Proof.node q208 q207)
     have q210 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q7 q205 q206) (@Cash.Proof.ajs (Obj.El q2) q7 q207 q208) q209
     have q212 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q10) rfl
     have q213 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q39) rfl
     have q214 := Cash.Proof.mulL _ _ _ _ _ _ q212 q213 (@Cash.Proof.aj _ _ _ _)
     have q215 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q52)) q214
     have q216 := @Cash.Proof.cLeaf (Obj.El q2) q7 q10 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q217 := Cash.Proof.left1 _ _ _ _ _ q216 (@Cash.Proof.azr (Obj.El q2) q7 q205)
     have q218 := @Cash.Proof.aLeaf (Obj.El q2) q7 q39 (⟨0, 38629436, 0⟩) (⟨0, 2, 0⟩) (⟨0, 38629438, 0⟩) rfl
     let q219 := Cash.Proof.leaf ⟨0, 38629438, 0⟩ q39
     have q220 := Cash.Proof.left1 _ _ _ _ _ q218 (@Cash.Proof.aj (Obj.El q2) q7 q208 q219)
     have q221 := @Cash.Proof.aj (Obj.El q2) q7 q205 (Cash.Proof.node q208 q219)
     have q223 := And.right (And.right (And.right (Cash.L.HRules.hnpow q9 J)))
     have q224 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
     have q225 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q13) (@Cash.Proof.normAtom (Obj.El q2) q7 (hlog q9)) q224
     have q226 := @Cash.Proof.cLeaf (Obj.El q2) q7 q97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q227 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q96) q226
     have q228 := @Cash.Proof.normSub (Obj.El q2) _ (q13 * hlog q9) q96 q194 q134 (Cash.Proof.node q194 q134) q225 q227 (@Cash.Proof.aj (Obj.El q2) q7 q194 q134)
     have q229 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q228 q223
     have q230 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q14) rfl
     have q231 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q97) rfl
     have q232 := Cash.Proof.mulL _ _ _ _ _ _ q230 q231 (@Cash.Proof.aj _ _ _ _)
     have q233 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q229)) q232
     have q234 := @Cash.Proof.hpos (Obj.El q2) q7 (⟨669397150367121, 0, 24999999⟩) rfl
     have q235 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨669397150367121, 0, 24999999⟩) (⟨0, 669397150367121, 24999999⟩) (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps) rfl
     have q236 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨669397150367121, 0, 24999999⟩) (⟨38629438, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q39) rfl
     have q237 := Cash.Proof.mulL _ _ _ _ _ _ q235 q236 (@Cash.Proof.aj _ _ _ _)
     let q238 := Cash.Proof.leaf ⟨38629438, 0, 0⟩ q39
     let q239 := Cash.Proof.node q130 q174
     have q240 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.leaf ⟨0, 669397150367121, 24999999⟩ Cash.Proof.eps) (Cash.Proof.node q238 q239)
     have q241 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q7 q238 q239) q240
     have q243 := @Cash.Proof.cLeaf (Obj.El q2) q7 q97 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q244 := @Cash.Proof.right1 (Obj.El q2) _ q130 q174 (Cash.Proof.leaf ⟨2, 0, 0⟩ q97) Cash.Proof.z q130 q243 (@Cash.Proof.azr (Obj.El q2) q7 q130)
     have q245 := Cash.Proof.right1 _ _ _ _ _ q244 (@Cash.Proof.aj (Obj.El q2) q7 q238 q130)
     let q246 := Cash.Proof.leaf ⟨0, 2, 0⟩ q14
     let q247 := Cash.Proof.node q238 q130
     have q248 := Cash.Proof.left1 _ _ _ _ _ q245 (@Cash.Proof.aj (Obj.El q2) q7 q246 q247)
     have q249 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.leaf ⟨0, 669397150367121, 24999999⟩ Cash.Proof.eps) (Cash.Proof.node q246 q247)
     have q251 := @Cash.Proof.aLeaf (Obj.El q2) q7 Cash.Proof.eps (⟨669397125367121, 0, 24999999⟩) (⟨0, 669397150367121, 24999999⟩) (⟨0, 1, 0⟩) rfl
     have q252 := @Cash.Proof.cLeaf (Obj.El q2) q7 q14 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q253 := @Cash.Proof.cLeaf (Obj.El q2) q7 q39 (⟨0, 38629438, 0⟩) (⟨38629438, 0, 0⟩) rfl
     have q254 := @Cash.Proof.right0 (Obj.El q2) _ q238 q130 q219 Cash.Proof.z q130 q253 (@Cash.Proof.azl (Obj.El q2) q7 q130)
     have q255 := @Cash.Proof.both (Obj.El q2) _ q208 q219 q246 q247 Cash.Proof.z q130 q130 q252 q254 (@Cash.Proof.azl (Obj.El q2) q7 q130)
     have q256 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q130
     have q257 := @Cash.Proof.both (Obj.El q2) _ q205 (Cash.Proof.node q208 q219) (Cash.Proof.leaf ⟨0, 669397150367121, 24999999⟩ Cash.Proof.eps) (Cash.Proof.node q246 q247) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q130 (Cash.Proof.node
       (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q130) q251 q255 q256
     have q259 := @Cash.Proof.cLeaf (Obj.El q2) q7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q260 := Cash.Proof.both _ _ _ _ _ _ _ q259 q89 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
     have q265 := @Cash.Proof.hpos (Obj.El q2) q7 (⟨9657359, 0, 49999999⟩) rfl
     have q266 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨9657359, 0, 49999999⟩) (⟨0, 9657359, 49999999⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q10) rfl
     have q267 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9657359, 0, 49999999⟩) (⟨9657359, 0, 49999999⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q14) rfl
     have q268 := Cash.Proof.mulL _ _ _ _ _ _ q266 q267 (@Cash.Proof.aj _ _ _ _)
     have q269 := @Cash.Proof.hpos (Obj.El q2) q7 (⟨23199536487416319293439, 0, 2499999999999999⟩) rfl
     have q270 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨23199536487416319293439, 0, 2499999999999999⟩) (⟨23199536487416319293439, 0, 2499999999999999⟩) (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps) rfl
     have q271 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨23199536487416319293439, 0, 2499999999999999⟩) (⟨0, 334698557854881, 24999999⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q39) rfl
     have q272 := Cash.Proof.mulL _ _ _ _ _ _ q270 q271 (@Cash.Proof.aj _ _ _ _)
     let q273 : (Obj.El q2) := Cash.Proof.leaf ⟨23199536487416319293439, 0, 2499999999999999⟩ Cash.Proof.eps
     let q274 := Cash.Proof.leaf ⟨0, 9657359, 49999999⟩ q10
     let q275 := Cash.Proof.leaf ⟨0, 334698557854881, 24999999⟩ q39
     let q276 := Cash.Proof.leaf ⟨9657359, 0, 49999999⟩ q14
     have q277 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q273 q274) (Cash.Proof.node q276 q275)
     have q278 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q7 q273 q274) (@Cash.Proof.ajs (Obj.El q2) q7 q275 q276) q277
     let q281 := Cash.Proof.pre q13 1 q39
     let q282 := Cash.Proof.leaf ⟨1, 0, 0⟩ q281
     let q283 := Cash.Proof.node q54 q282
     let q284 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
     let q285 := Cash.Proof.node q84 q284
     let q286 := Cash.Proof.node q283 q285
     have q287 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q16 rfl
     have q288 := Cash.Proof.preL q13 _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q7 q39)
     have q289 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q288 rfl
     have q290 := @Cash.Proof.mulR (Obj.El q2) _ q54 q284 (Cash.Proof.leaf ⟨0, 1, 0⟩ q23) q84 q282 (Cash.Proof.node q282 q84) q287 q289 (@Cash.Proof.ajs (Obj.El q2) q7 q84 q282)
     have q291 := @Cash.Proof.both (Obj.El q2) _ q54 q284 q282 q84 q283 q285 q286 (@Cash.Proof.aj (Obj.El q2) q7 q54 q282) (@Cash.Proof.ajs (Obj.El q2) q7 q284 q84) (@Cash.Proof.aj (Obj.El q2) q7 q283 q285)
     have q292 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q7 q10) rfl
     have q293 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q7 q39) rfl
     have q294 := Cash.Proof.mulR _ _ _ _ _ _ q292 q293 (@Cash.Proof.aj (Obj.El q2) q7 q54 q284)
     have q296 := fun (q280 : Cash.L.D q286 3) => Cash.L.Product.conflict _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q294 q290 q291) _ 4 _ (@Cash.L.topD _ _ _) (Cash.L.packD _ _ q52) q280 rfl
     have q297 := @Cash.L.unpackD (Obj.El q2) q7 q286 Cash.Proof.Kind.eq (Cash.L.refute _ _ q296)
     have q298 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q10) rfl
     have q299 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q281) (@Eq.refl Bool true)
     let q300 := Cash.Proof.leaf ⟨0, 1, 1⟩ q10
     let q301 := Cash.Proof.leaf ⟨0, 1, 1⟩ q281
     have q302 := Cash.Proof.mulL _ _ _ _ _ _ q298 q299 (@Cash.Proof.aj (Obj.El q2) q7 q300 q301)
     have q303 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q14) rfl
     have q304 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q39) rfl
     have q305 := Cash.Proof.mulL _ _ _ _ _ _ q303 q304 (@Cash.Proof.aj _ _ q81 _)
     let q306 := Cash.Proof.leaf ⟨1, 0, 1⟩ q39
     have q307 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q300 q301) (Cash.Proof.node q81 q306)
     have q308 := Cash.Proof.heqMul _ _ _ q297 (Cash.Proof.mulL _ _ _ _ _ _ q302 q305 q307)
     let q310 := Cash.Proof.pre q96 1 q39
     let q311 := Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ q310
     let q312 := Cash.Proof.node q35 q311
     let q313 := Cash.Proof.pre q8 1 q39
     let q314 := Cash.Proof.leaf ⟨0, 50000000, 34657358⟩ q313
     let q315 := Cash.Proof.node q134 q314
     have q316 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q27) rfl
     have q317 := Cash.Proof.preL q8 _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q7 q39)
     have q318 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 50000000, 34657358⟩) (⟨0, 50000000, 34657358⟩) q317 rfl
     have q319 := @Cash.Proof.mulR (Obj.El q2) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 50000000, 34657358⟩ q39) q35 q35 q314 (Cash.Proof.node q35 q314) q316 q318 (@Cash.Proof.aj (Obj.El q2) q7 q35 q314)
     have q320 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q97) rfl
     have q321 := Cash.Proof.preL q96 _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q7 q39)
     have q322 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) q321 rfl
     have q323 := Cash.Proof.mulR _ _ _ _ _ _ q320 q322 (@Cash.Proof.ajs (Obj.El q2) q7 q134 q311)
     have q324 := @Cash.Proof.both (Obj.El q2) _ q35 q314 q311 q134 q312 q315 (Cash.Proof.node q312 q315) (@Cash.Proof.aj (Obj.El q2) q7 q35 q311) (@Cash.Proof.ajs (Obj.El q2) q7 q314 q134) (@Cash.Proof.aj (Obj.El q2) q7 q312 q315)
     have q327 := @Cash.Proof.cLeaf (Obj.El q2) q7 q310 (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) rfl
     have q328 := Cash.Proof.both _ _ _ _ _ _ _ q28 q327 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
     have q329 := @Cash.Proof.cLeaf (Obj.El q2) q7 q313 (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
     have q330 := Cash.Proof.both _ _ _ _ _ _ _ q167 q329 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
     have q331 := Cash.Proof.both _ _ _ _ _ _ _ q328 q330 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
     let q332 := Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ q313
     have q334 := @Cash.Proof.hpos (Obj.El q2) q7 (⟨1201132532854881, 0, 24999999⟩) rfl
     have q335 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1201132532854881, 0, 24999999⟩) (⟨0, 1201132532854881, 24999999⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q27) rfl
     have q336 := Cash.Proof.mLeaf _ _ _ (⟨0, 50000000, 34657358⟩) (⟨1201132532854881, 0, 24999999⟩) (⟨0, 69314718, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q310) rfl
     let q337 := Cash.Proof.leaf ⟨0, 1201132532854881, 24999999⟩ q27
     let q338 := Cash.Proof.leaf ⟨0, 69314718, 0⟩ q310
     have q339 := Cash.Proof.mulL _ _ _ _ _ _ q335 q336 (@Cash.Proof.aj (Obj.El q2) q7 q337 q338)
     have q340 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1201132532854881, 0, 24999999⟩) (⟨1201132532854881, 0, 24999999⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q97) rfl
     have q341 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1201132532854881, 0, 24999999⟩) (⟨69314718, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q313) rfl
     have q342 := Cash.Proof.mulL _ _ _ _ _ _ q340 q341 (@Cash.Proof.aj _ _ _ _)
     let q343 := Cash.Proof.leaf ⟨1201132532854881, 0, 24999999⟩ q97
     let q344 := Cash.Proof.node q343 (Cash.Proof.leaf ⟨69314718, 0, 0⟩ q313)
     have q345 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q337 q338) q344
     let q347 := Cash.Proof.node q301 q338
     have q348 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q7 q301 q338) (@Cash.Proof.aj (Obj.El q2) q7 q300 q347)
     let q349 := Cash.Proof.node q300 q347
     have q350 := Cash.Proof.right1 _ _ _ _ _ q348 (@Cash.Proof.aj (Obj.El q2) q7 q337 q349)
     let q351 := Cash.Proof.node q306 q344
     have q352 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q7 q306 q344) (@Cash.Proof.aj (Obj.El q2) q7 q81 q351)
     have q353 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q337 q349) (Cash.Proof.node q81 q351)
     have q355 := @Cash.Proof.aLeaf (Obj.El q2) q7 q10 (⟨34657359, 0, 49999999⟩) (⟨0, 1, 1⟩) (⟨9657359, 0, 49999999⟩) rfl
     let q356 := Cash.Proof.leaf ⟨9657359, 0, 49999999⟩ q10
     have q357 := Cash.Proof.right0 _ _ _ _ _ q355 (@Cash.Proof.aj (Obj.El q2) q7 q356 q347)
     let q358 := Cash.Proof.node q356 q347
     have q359 := Cash.Proof.right1 _ _ _ _ _ q357 (@Cash.Proof.aj (Obj.El q2) q7 q337 q358)
     have q360 := @Cash.Proof.aLeaf (Obj.El q2) q7 q39 (⟨0, 34657359, 49999999⟩) (⟨1, 0, 1⟩) (⟨0, 9657359, 49999999⟩) rfl
     let q361 := Cash.Proof.leaf ⟨0, 9657359, 49999999⟩ q39
     have q362 := Cash.Proof.right0 _ _ _ _ _ q360 (@Cash.Proof.aj (Obj.El q2) q7 q361 q344)
     let q363 := Cash.Proof.node q361 q344
     have q364 := Cash.Proof.right1 _ _ _ _ _ q362 (@Cash.Proof.aj (Obj.El q2) q7 q81 q363)
     have q365 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q337 q358) (Cash.Proof.node q81 q363)
     have q366 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨34657359, 0, 49999999⟩) (⟨34657359, 0, 49999999⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q10) rfl
     have q367 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨34657359, 0, 49999999⟩) (⟨0, 34657359, 49999999⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q39) rfl
     have q368 := Cash.Proof.mulL _ _ _ _ _ _ q366 q367 (@Cash.Proof.aj _ _ _ _)
     have q369 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q52)) q368
     have q371 := Cash.Proof.both _ _ _ _ _ _ _ q28 q329 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
     have q373 := Cash.Proof.right1 _ _ _ _ _ q226 (@Cash.Proof.azr (Obj.El q2) q7 q35)
     have q378 := @Cash.Proof.hpos (Obj.El q2) q7 (⟨34657359, 0, 49999999⟩) rfl
     have q379 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨34657359, 0, 49999999⟩) (⟨0, 34657359, 49999999⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q27) rfl
     have q380 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨34657359, 0, 49999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q313) rfl
     have q381 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.leaf ⟨0, 34657359, 49999999⟩ q27) (Cash.Proof.leaf ⟨1, 0, 0⟩ q313)
     have q383 := @Cash.Proof.aLeaf (Obj.El q2) q7 q313 (⟨69314718, 0, 0⟩) (⟨1, 0, 0⟩) (⟨69314719, 0, 0⟩) rfl
     let q384 := Cash.Proof.leaf ⟨69314719, 0, 0⟩ q313
     have q385 := Cash.Proof.left1 _ _ _ _ _ q383 (@Cash.Proof.aj (Obj.El q2) q7 q343 q384)
     let q386 := Cash.Proof.node q343 q384
     have q387 := Cash.Proof.left1 _ _ _ _ _ q385 (@Cash.Proof.aj (Obj.El q2) q7 q361 q386)
     let q388 := Cash.Proof.node q361 q386
     have q389 := Cash.Proof.left1 _ _ _ _ _ q387 (@Cash.Proof.aj (Obj.El q2) q7 q81 q388)
     have q390 := @Cash.Proof.aLeaf (Obj.El q2) q7 q27 (⟨0, 1201132532854881, 24999999⟩) (⟨0, 34657359, 49999999⟩) (⟨0, 2402265100367121, 49999999⟩) rfl
     let q391 := Cash.Proof.leaf ⟨0, 2402265100367121, 49999999⟩ q27
     have q392 := Cash.Proof.left0 _ _ _ _ _ q390 (@Cash.Proof.aj (Obj.El q2) q7 q391 q358)
     have q393 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q391 q358) (Cash.Proof.node q81 q388)
     have q395 := @Cash.Proof.cLeaf (Obj.El q2) q7 q10 (⟨0, 9657359, 49999999⟩) (⟨9657359, 0, 49999999⟩) rfl
     have q396 := @Cash.Proof.right0 (Obj.El q2) _ q356 q347 q274 Cash.Proof.z q347 q395 (@Cash.Proof.azl (Obj.El q2) q7 q347)
     let q397 := Cash.Proof.node q273 q391
     have q398 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q7 q273 q391) q396 (@Cash.Proof.aj (Obj.El q2) q7 q397 q347)
     have q399 := @Cash.Proof.aLeaf (Obj.El q2) q7 q14 (⟨9657359, 0, 49999999⟩) (⟨1, 0, 1⟩) (⟨34657359, 0, 49999999⟩) rfl
     have q400 := @Cash.Proof.aLeaf (Obj.El q2) q7 q39 (⟨0, 334698557854881, 24999999⟩) (⟨0, 9657359, 49999999⟩) (⟨0, 669397125367121, 49999999⟩) rfl
     let q401 := Cash.Proof.leaf ⟨0, 669397125367121, 49999999⟩ q39
     have q402 := Cash.Proof.right0 _ _ _ _ _ q400 (@Cash.Proof.aj (Obj.El q2) q7 q401 q386)
     let q403 := Cash.Proof.leaf ⟨34657359, 0, 49999999⟩ q14
     let q404 := Cash.Proof.node q401 q386
     have q405 := Cash.Proof.both _ _ _ _ _ _ _ q399 q402 (@Cash.Proof.aj (Obj.El q2) q7 q403 q404)
     have q406 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q397 q347) (Cash.Proof.node q403 q404)
     let q409 := Cash.Proof.leaf ⟨100000000, 0, 69314718⟩ q310
     let q410 := Cash.Proof.node q35 q409
     let q411 := Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ q313
     let q412 := Cash.Proof.node q134 q411
     let q413 := Cash.Proof.node q410 q412
     have q414 := @Cash.Proof.both (Obj.El q2) _ q35 q411 q409 q134 q410 q412 q413 (@Cash.Proof.aj (Obj.El q2) q7 q35 q409) (@Cash.Proof.ajs (Obj.El q2) q7 q411 q134) (@Cash.Proof.aj (Obj.El q2) q7 q410 q412)
     have q415 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 100000000, 69314718⟩) (⟨0, 100000000, 69314718⟩) q317 rfl
     have q416 := @Cash.Proof.mulR (Obj.El q2) _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ q39) q35 q35 q411 (Cash.Proof.node q35 q411) q316 q415 (@Cash.Proof.aj (Obj.El q2) q7 q35 q411)
     have q417 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 100000000, 69314718⟩) (⟨100000000, 0, 69314718⟩) q321 rfl
     have q418 := Cash.Proof.mulR _ _ _ _ _ _ q320 q417 (@Cash.Proof.ajs (Obj.El q2) q7 q134 q409)
     have q422 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨2402265100367121, 0, 49999999⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q27) rfl
     have q423 := Cash.Proof.mLeaf _ _ _ (⟨100000000, 0, 69314718⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨69314718, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q310) rfl
     let q424 := Cash.Proof.leaf ⟨2402265100367121, 0, 49999999⟩ q27
     let q425 := Cash.Proof.leaf ⟨69314718, 0, 0⟩ q310
     have q426 := Cash.Proof.mulL _ _ _ _ _ _ q422 q423 (@Cash.Proof.aj (Obj.El q2) q7 q424 q425)
     have q427 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨0, 2402265100367121, 49999999⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q97) rfl
     have q428 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2402265100367121, 0, 49999999⟩) (⟨0, 69314718, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q313) rfl
     have q429 := Cash.Proof.mulL _ _ _ _ _ _ q427 q428 (@Cash.Proof.aj _ _ _ _)
     let q430 := Cash.Proof.leaf ⟨0, 2402265100367121, 49999999⟩ q97
     have q431 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q424 q425) (Cash.Proof.node q430 (Cash.Proof.leaf ⟨0, 69314718, 0⟩ q313))
     let q434 := Cash.Proof.node (Cash.Proof.node q282 (Cash.Proof.leaf ⟨2, 0, 0⟩ q11)) (Cash.Proof.node q84 (Cash.Proof.leaf ⟨0, 2, 0⟩ q313))
     have q435 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q281) rfl
     have q436 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q11) rfl
     let q437 := Cash.Proof.leaf ⟨1, 0, 1⟩ q281
     have q438 := Cash.Proof.mulL _ _ _ _ _ _ q435 q436 (@Cash.Proof.aj (Obj.El q2) q7 q437 q12)
     have q439 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q14) rfl
     have q440 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q313) rfl
     have q441 := Cash.Proof.mulL _ _ _ _ _ _ q439 q440 (@Cash.Proof.aj _ _ q15 _)
     let q442 := Cash.Proof.leaf ⟨0, 1, 0⟩ q313
     have q443 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q437 q12) (Cash.Proof.node q15 q442)
     have q445 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q317 rfl
     have q446 := @Cash.Proof.mulR (Obj.El q2) _ q54 q284 q35 q12 q442 (Cash.Proof.node q12 q442) q19 q445 (@Cash.Proof.aj (Obj.El q2) q7 q12 q442)
     have q447 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q288 rfl
     have q448 := @Cash.Proof.mulR (Obj.El q2) _ q54 q284 (Cash.Proof.leaf ⟨0, 1, 1⟩ q23) q15 q437 (Cash.Proof.node q437 q15) q17 q447 (@Cash.Proof.ajs (Obj.El q2) q7 q15 q437)
     have q449 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Obj.El q2) q7 q12 q437) (@Cash.Proof.ajs (Obj.El q2) q7 q442 q15) q443
     have q450 := @Cash.L.topD (Obj.El q2) q7 (Cash.Proof.node q35 (Cash.Proof.leaf ⟨0, 1, 1⟩ q23))
     have q452 := fun (q433 : Cash.L.D q434 3) => have q444 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos (Obj.El q2) q7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q438 q441 q443) q433 :);
       (Cash.L.Product.conflict _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q446 q448 q449) _ 4 _ q450 (Cash.L.packD _ _ q52) q444 (@Eq.refl Bool true) :)
     have q453 := @Cash.L.unpackD (Obj.El q2) q7 q434 Cash.Proof.Kind.eq (Cash.L.refute _ _ q452)
     have q454 := Cash.Proof.heqMul _ _ _ q453 (Cash.Proof.mulL _ _ _ _ _ _ q438 q441 q443)
     let q455 := Cash.Proof.node q437 q425
     have q456 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs (Obj.El q2) q7 q425 q437) (@Cash.Proof.aj (Obj.El q2) q7 q455 q12)
     let q457 := Cash.Proof.node q455 q12
     have q458 := Cash.Proof.left1 _ _ _ _ _ q456 (@Cash.Proof.aj (Obj.El q2) q7 q424 q457)
     have q459 := @Cash.Proof.aLeaf (Obj.El q2) q7 q313 (⟨0, 69314718, 0⟩) (⟨0, 1, 0⟩) (⟨0, 69314719, 0⟩) rfl
     let q460 := Cash.Proof.leaf ⟨0, 69314719, 0⟩ q313
     have q461 := Cash.Proof.left1 _ _ _ _ _ q459 (@Cash.Proof.aj (Obj.El q2) q7 q430 q460)
     let q462 := Cash.Proof.node q430 q460
     have q463 := Cash.Proof.right1 _ _ _ _ _ q461 (@Cash.Proof.aj (Obj.El q2) q7 q15 q462)
     have q464 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q424 q457) (Cash.Proof.node q15 q462)
     have q466 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨23199536487416319293439, 0, 2499999999999999⟩) (⟨0, 23199536487416319293439, 2499999999999999⟩) (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps) rfl
     have q467 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨23199536487416319293439, 0, 2499999999999999⟩) (⟨669397125367121, 0, 49999999⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q39) rfl
     have q468 := Cash.Proof.mulL _ _ _ _ _ _ q466 q467 (@Cash.Proof.aj _ _ _ _)
     have q469 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.leaf ⟨0, 23199536487416319293439, 2499999999999999⟩ Cash.Proof.eps) q424
     let q470 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 23199536487416319293439, 2499999999999999⟩ Cash.Proof.eps) q424
     have q471 := Cash.Proof.right0 _ _ _ _ _ q469 (@Cash.Proof.aj (Obj.El q2) q7 q470 q457)
     let q472 := Cash.Proof.leaf ⟨669397125367121, 0, 49999999⟩ q39
     let q473 := Cash.Proof.node q472 q462
     have q474 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q7 q472 q462) (@Cash.Proof.aj (Obj.El q2) q7 q15 q473)
     let q475 := Cash.Proof.node q470 q457
     have q476 := @Cash.Proof.aj (Obj.El q2) q7 q475 (Cash.Proof.node q15 q473)
     have q478 := @Cash.Proof.aLeaf (Obj.El q2) q7 q14 (⟨0, 34657359, 49999999⟩) (⟨0, 1, 1⟩) (⟨0, 59657359, 49999999⟩) rfl
     have q479 := @Cash.Proof.aLeaf (Obj.El q2) q7 q97 (⟨34657359, 0, 49999999⟩) (⟨0, 2402265100367121, 49999999⟩) (⟨0, 1201132532854881, 24999999⟩) rfl
     let q480 := Cash.Proof.leaf ⟨0, 1201132532854881, 24999999⟩ q97
     have q481 := Cash.Proof.right0 _ _ _ _ _ q479 (@Cash.Proof.aj (Obj.El q2) q7 q480 q460)
     let q482 := Cash.Proof.node q480 q460
     have q483 := Cash.Proof.right1 _ _ _ _ _ q481 (@Cash.Proof.aj (Obj.El q2) q7 q472 q482)
     let q484 := Cash.Proof.leaf ⟨0, 59657359, 49999999⟩ q14
     let q485 := Cash.Proof.node q472 q482
     have q486 := Cash.Proof.both _ _ _ _ _ _ _ q478 q483 (@Cash.Proof.aj (Obj.El q2) q7 q484 q485)
     have q487 := @Cash.Proof.aj (Obj.El q2) q7 q475 (Cash.Proof.node q484 q485)
     have q488 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 34657359, 49999999⟩) (⟨0, 34657359, 49999999⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q14) rfl
     have q489 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q97) rfl
     have q490 := Cash.Proof.mulL _ _ _ _ _ _ q488 q489 (@Cash.Proof.aj _ _ _ _)
     have q491 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q229)) q490
     have q493 := @Cash.Proof.cLeaf (Obj.El q2) q7 q281 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q494 := @Cash.Proof.cLeaf (Obj.El q2) q7 q310 (⟨0, 69314718, 0⟩) (⟨69314718, 0, 0⟩) rfl
     have q495 := @Cash.Proof.both (Obj.El q2) _ q301 q338 q437 q425 Cash.Proof.z Cash.Proof.z Cash.Proof.z q493 q494 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
     have q496 := @Cash.Proof.right0 (Obj.El q2) _ q455 q12 q347 Cash.Proof.z q12 q495 (@Cash.Proof.azl (Obj.El q2) q7 q12)
     have q497 := @Cash.Proof.cLeaf (Obj.El q2) q7 Cash.Proof.eps (⟨23199536487416319293439, 0, 2499999999999999⟩) (⟨0, 23199536487416319293439, 2499999999999999⟩) rfl
     have q498 := @Cash.Proof.cLeaf (Obj.El q2) q7 q27 (⟨0, 2402265100367121, 49999999⟩) (⟨2402265100367121, 0, 49999999⟩) rfl
     have q499 := @Cash.Proof.both (Obj.El q2) _ q273 q391 (Cash.Proof.leaf ⟨0, 23199536487416319293439, 2499999999999999⟩ Cash.Proof.eps) q424 Cash.Proof.z Cash.Proof.z Cash.Proof.z q497 q498 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
     have q500 := Cash.Proof.both _ _ _ _ _ _ _ q499 q496 (@Cash.Proof.azl (Obj.El q2) q7 q12)
     have q501 := @Cash.Proof.aLeaf (Obj.El q2) q7 q14 (⟨34657359, 0, 49999999⟩) (⟨0, 59657359, 49999999⟩) (⟨0, 1, 1⟩) rfl
     have q502 := @Cash.Proof.cLeaf (Obj.El q2) q7 q39 (⟨0, 669397125367121, 49999999⟩) (⟨669397125367121, 0, 49999999⟩) rfl
     have q503 := @Cash.Proof.cLeaf (Obj.El q2) q7 q97 (⟨1201132532854881, 0, 24999999⟩) (⟨0, 1201132532854881, 24999999⟩) rfl
     have q504 := @Cash.Proof.cLeaf (Obj.El q2) q7 q313 (⟨69314719, 0, 0⟩) (⟨0, 69314719, 0⟩) rfl
     have q505 := Cash.Proof.both _ _ _ _ _ _ _ q503 q504 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
     have q506 := @Cash.Proof.both (Obj.El q2) _ q401 q386 q472 q482 Cash.Proof.z Cash.Proof.z Cash.Proof.z q502 q505 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
     have q507 := @Cash.Proof.both (Obj.El q2) _ q403 q404 q484 q485 q15 Cash.Proof.z q15 q501 q506 (@Cash.Proof.azr (Obj.El q2) q7 q15)
     have q508 := Cash.Proof.both _ _ _ _ _ _ _ q500 q507 (@Cash.Proof.aj (Obj.El q2) q7 q12 q15)
     have q511 := fun (q1 : (¬q3 ≤ hnatCast (2 ^ J) :)) => have q161 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q160 (Cash.Proof.negLE _ _ _ q1) :); have q170 := (fun (q133 : Cash.L.D q135 6) =>
       Cash.L.OrderBox.conflict _ _ _ _ _ _ q136 q164 q166 q137 _ _ 2 5 (Cash.L.refute _ _ q154) (@Cash.L.topD (Obj.El q2) q7 q159) (Cash.L.negD _ _ 1 q163 (Cash.L.packD _ _ q161)) (Cash.L.negD _ _ _ q168 q133) (@Eq.refl Bool true) :);
       have q171 := (@Cash.L.unpackD (Obj.El q2) q7 q135 Cash.Proof.Kind.gt (Cash.L.refute _ _ q170) :); have q176 := (Cash.Proof.hmul _ _ _ _ _ q171 (@Cash.Proof.hpos (Obj.El q2) q7 (⟨2, 0, 0⟩) rfl)
       (Cash.Proof.mulL _ _ _ _ _ _ q172 q173 q175) :); have q177 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q132 q176 (@Cash.Proof.both _ _ _ q130 _ q174 _ _ _ (@Cash.Proof.cLeaf _ _ q27 _ _ (@Eq.refl Bool true))
       (@Cash.Proof.aj _ _ q130 q174) (@Cash.Proof.azl _ _ _)) :); have q178 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q126 q177 (@Cash.Proof.right1 _ _ q130 q174 _ _ q130 (@Cash.Proof.cLeaf _ _ q97 _ _
       (@Eq.refl Bool true)) (@Cash.Proof.azr _ _ q130)) :); have q179 := (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ Cash.Proof.Kind.gt q178) :); have q181 := (fun (q88 : q13 = 0) =>
       have q93 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q92 q88 :); have q180 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q93) (Cash.L.negD _ _ _ q89 q179) :); (Cash.L.botD _ q180 :) :); have q188 := (fun (q87 : Cash.L.D
       (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q23)) 1) => have q187 := (fun (q182 : 1 ≤ q13) => have q183 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _
       (@Cash.Proof.normSub _ _ q13 _ q130 _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q13) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normOne (Obj.El q2) q7) q68) (@Cash.Proof.ajs _ _ q130 _)) q182 :); have q186 := (Cash.L.intersect _ 5 2
       (Cash.L.packD _ _ q183) (Cash.L.negD _ _ _ q185 q87) :); (Cash.L.botD _ q186 :) :); (Or.elim (Cash.L.HRules.hnatGap J) q181 q187 :) :); have q190 := (fun (q86 : Cash.L.D q85 1) => Cash.L.Product.conflict _ _ _
       (@Cash.Proof.mulL _ _ _ _ q54 q54 q84 q85 (@Cash.Proof.mLeaf _ _ _ q10 q10 _ _ _ (@Cash.Proof.epsL (Obj.El q2) q7 q10) rfl) (@Cash.Proof.mLeaf _ _ q23 q10 q14 _ _ _ q16 rfl) (@Cash.Proof.aj _ _ q54 q84)) _ 1 _
       (Cash.L.refute _ _ q188) (Cash.L.packD _ Cash.Proof.Kind.gt q75) q86 rfl :); have q196 := (@Cash.L.unpackD (Obj.El q2) q7 q195 Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q193 (Cash.L.refute _ _ q190)) :);
       have q200 := (Cash.Proof.hmul _ _ _ _ _ q196 (@Cash.Proof.hpos (Obj.El q2) q7 (⟨2, 0, 0⟩) rfl) q199 :); have q211 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q47 q201 q204) q200 q210 :);
       have q222 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q211 q215 (Cash.Proof.both _ _ _ _ _ _ _ q217 q220 q221) :); have q242 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _
       (Cash.Proof.hmul _ _ _ _ _ q71 q234 q237) q177 q241 :); have q250 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q233 q242 (Cash.Proof.right1 _ _ _ _ _ q248 q249) :);
       have q258 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q222 q250 q257 :); have q261 := (Cash.L.negD _ _ 1 q260 (Cash.L.packD _ Cash.Proof.Kind.gt q258) :); have q263 := (fun (q83 : Cash.L.D q85 5) =>
       Cash.L.Product.conflict _ _ _ (@Cash.Proof.mulL _ _ _ _ q54 q54 q84 q85 (@Cash.Proof.mLeaf _ _ _ q10 q10 _ _ _ (@Cash.Proof.epsL (Obj.El q2) q7 q10) rfl) (@Cash.Proof.mLeaf _ _ q23 q10 q14 _ _ _ q16 rfl)
       (@Cash.Proof.aj _ _ q54 q84)) 2 1 _ q261 (Cash.L.packD _ Cash.Proof.Kind.gt q75) q83 rfl :); have q264 := (@Cash.L.unpackD (Obj.El q2) q7 q195 Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q193 (Cash.L.refute _ _ q263)) :);
       have q279 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q47 q269 q272) (Cash.Proof.hmul _ _ _ _ _ q264 q265 q268) q278 :); have q326 := (fun (q309 : Cash.L.D
       (Cash.Proof.node q312 q315) 5) => Cash.L.Product.conflict _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q319 q323 q324) _ _ _ (Cash.L.refute _ _ q170) q67 q309 rfl :); have q333 := (@Cash.L.unpackD (Obj.El q2) q7 (Cash.Proof.node
       (Cash.Proof.node q30 (Cash.Proof.leaf ⟨0, 50000000, 34657358⟩ q310)) (Cash.Proof.node q98 q332)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q331 (Cash.L.refute _ _ q326)) :); have q346 := (Cash.Proof.hmul _ _ _ _ _ q333 q334
       (Cash.Proof.mulL _ _ _ _ _ _ q339 q342 q345) :); have q354 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q308 q346 (Cash.Proof.both _ _ _ _ _ _ _ q350 q352 q353) :); have q370 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q369 q354
       (Cash.Proof.both _ _ _ _ _ _ _ q359 q364 q365) :); have q374 := (Cash.L.packD _ Cash.Proof.Kind.gt (Cash.Proof.hadd _ _ _ _ _ q124 q171 q373) :); have q376 := (fun (q372 : Cash.L.D (Cash.Proof.node q35 q314) 5) =>
       Cash.L.Product.conflict _ _ _ q319 1 _ _ q374 q67 q372 rfl :); have q377 := (@Cash.L.unpackD (Obj.El q2) q7 (Cash.Proof.node q30 q332) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q371 (Cash.L.refute _ _ q376)) :);
       have q382 := (Cash.Proof.hmul _ _ _ _ _ q377 q378 (Cash.Proof.mulL _ _ _ _ _ _ q379 q380 q381) :); have q394 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q370 q382 (Cash.Proof.both _ _ _ _ _ _ _ q392 q389 q393) :);
       have q407 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q279 q394 (Cash.Proof.both _ _ _ _ _ _ _ q398 q405 q406) :); have q420 := (fun (q408 : Cash.L.D q413 6) => Cash.L.Product.conflict _ _ _
       (Cash.Proof.mulL _ _ _ _ _ _ q416 q418 q414) _ _ _ (Cash.L.refute _ _ q170) q46 q408 (@Eq.refl Bool true) :); have q421 := (@Cash.L.unpackD (Obj.El q2) q7 q413 Cash.Proof.Kind.gt (Cash.L.refute _ _ q420) :);
       have q432 := (Cash.Proof.hmul _ _ _ _ _ q421 q48 (Cash.Proof.mulL _ _ _ _ _ _ q426 q429 q431) :); have q465 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q432 q454 (Cash.Proof.both _ _ _ _ _ _ _ q458 q463 q464) :);
       have q477 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q71 q269 q468) q465 (Cash.Proof.both _ _ _ _ _ _ _ q471 q474 q476) :);
       have q492 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q491 q477 (Cash.Proof.right1 _ _ _ _ _ q486 q487) :); have q509 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q407 q492 q508 :);
       have q510 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q82 q509 (@Cash.Proof.both _ _ _ q81 q12 q15 _ _ _ (@Cash.Proof.cLeaf _ _ q11 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf _ _ q14 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl
       (Obj.El q2) q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q510 :)
     exact Classical.byContradiction q511)
  · have e : hlog M ≤ hlog H := by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := hlog (hnatCast M)
                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                    have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    have q6 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q4 (Tropic.Step.one q4) 2) (Tropic.Op.oneRow q4)
                                    let q7 := Tropic.Op.sub q4 q2 (hlog H)
                                    let q8 : (Hy ℝ) := hnatCast J ^ 4
                                    let q9 := q8 * q2
                                    let q10 := Q 510000000
                                    let q11 : (Hy ℝ) := hnatCast N0 ^ 6
                                    let q12 : (Hy ℝ) := hnatCast Geo.n
                                    let q13 := q12 ^ 128
                                    let q14 : (Tropic.Basis q4) := { base := 6412307, env := Tropic.fork q4 10 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 1 / 2) fun h => Tropic.Op.inv q4 2) (Tropic.fork q4 2 (fun h =>
                                                                       Tropic.Op.sub q4 (1 / 2) (hlog 2)) (Tropic.fork q4 3 (fun h => hlog 2) fun h => Tropic.Op.sub q4 q2 (hnatCast J * hlog 2)))) (Tropic.fork q4 7 (Tropic.fork q4 5
                                                                       (fun h => hnatCast J * hlog 2) (Tropic.fork q4 6 (fun h => q2) fun h => q7)) (Tropic.fork q4 8 (fun h => hlog H) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4
                                                                       (hlog H) q9) fun h => q9)))) (Tropic.fork q4 16 (Tropic.fork q4 13 (Tropic.fork q4 11 (fun h => Tropic.Step.one q4) (Tropic.fork q4 12 (fun h => q10) fun h =>
                                      hnatCast J)) (Tropic.fork q4 14 (fun h => q8) (Tropic.fork q4 15 (fun h => hnatCast N0) fun h => q11))) (Tropic.fork q4 19 (Tropic.fork q4 17 (fun h => q12) (Tropic.fork q4 18 (fun h => q13) fun h =>
                                      q12 ^ 1048576)) (Tropic.fork q4 20 (fun h => Tropic.Op.sub q4 (hnatCast J) q11) (Tropic.fork q4 21 (fun h => Tropic.Op.sub q4 (hnatCast N0) q13) fun h => Tropic.Op.sub q4 (q12 ^ 1048576) q10)))) }
                                    have q15 := Tropic.spot_intro q4 q14 0 (1 / 2) 6412307 rfl rfl
                                    have q16 := Tropic.spot_intro q4 q14 1 (Tropic.Op.inv q4 2) 6412307 rfl rfl
                                    have q17 := Tropic.spot_intro q4 q14 3 (hlog 2) 6412307 rfl rfl
                                    have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q14 2 _ 6412307 rfl rfl) _ _ q17 _ _ q15 (Tropic.Op.subRow q4 (1 / 2) (hlog 2))
                                    have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ q15 _ _ q16 _ _ q6) _ q18
                                    have q21 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q4 2)
                                    have q23 := fun (q20 : ¬Tropic.Good q4 true false (Tropic.Op.inv q4 2)) => Tropic.Op.scalePos _ _ _ _ q21 (Tropic.Step.sign_cover _ _ q20)
                                    have q24 := Tropic.Lin.ofGood _ _ _ (hlog 2) _ _ _ q16 (Classical.byContradiction q23)
                                    have q25 := Tropic.spot_intro q4 q14 2 (Tropic.Op.sub q4 (1 / 2) (hlog 2)) 6412307 rfl rfl
                                    have q26 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (1 / 2) (hlog 2))) (Tropic.Op.leSub q4 (1 / 2) (hlog 2)) (@And.left _ _ hlog_two)
                                    have q27 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 6412307 1)) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 2))) (Tropic.Lin.ofGood _ _ _ (hlog 2) _ _ _ q25 q26)
                                    have q28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (hlog 2) _ q19) _ q27
                                    have q30 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 4 _ 6412307 rfl rfl) _ _
                                      (@Tropic.spot_intro q4 q14 5 _ 6412307 rfl rfl) q2 _ (Tropic.spot_intro q4 q14 6 q2 6412307 rfl rfl) (@Tropic.Op.subRow q4 q2 _)))
                                    have q31 := Tropic.spot_intro q4 q14 5 (hnatCast J * hlog 2) 6412307 rfl rfl
                                    have q33 := Tropic.spot_intro q4 q14 4 (Tropic.Op.sub q4 q2 (hnatCast J * hlog 2)) 6412307 rfl rfl
                                    have q34 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q2 _) (@And.right _ _ logM))
                                    have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 q7 _ (Tropic.spot_intro q4 q14 7 q7 6412307 rfl rfl) _ _ (@Tropic.spot_intro q4 q14 8 _ 6412307 rfl rfl) q2 _
                                      (Tropic.spot_intro q4 q14 6 q2 6412307 rfl rfl) (@Tropic.Op.subRow q4 q2 _))) _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 9 _ 6412307 rfl rfl) q9 _
                                      (@Tropic.spot_intro q4 q14 10 q9 6412307 rfl rfl) _ _ (@Tropic.spot_intro q4 q14 8 _ 6412307 rfl rfl) (@Tropic.Op.subRow q4 _ q9)))
                                    have q40 := Tropic.spot_intro q4 q14 11 (Tropic.Step.one q4) 6412307 rfl rfl
                                    have q43 := fun (q41 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q41)
                                    let q44 := Tropic.Step.two q4
                                    have q45 := Tropic.Mag.ofUnit _ _ q44 _ (Tropic.Mag.ofOne _ _ _ q40)
                                    have q46 := Tropic.spot_intro q4 q14 13 (hnatCast J) 6412307 rfl rfl
                                    have q48 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 20 _ 6412307 rfl rfl) q11 _
                                      (Tropic.spot_intro q4 q14 16 q11 6412307 rfl rfl) _ _ q46 (@Tropic.Op.subRow q4 _ q11)))
                                    have q49 := Tropic.spot_intro q4 q14 20 (Tropic.Op.sub q4 (hnatCast J) q11) 6412307 rfl rfl
                                    have q50 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q11) jtr)
                                    have q54 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 21 _ 6412307 rfl rfl) q13 _
                                      (Tropic.spot_intro q4 q14 18 q13 6412307 rfl rfl) _ _ (@Tropic.spot_intro q4 q14 15 _ 6412307 rfl rfl) (@Tropic.Op.subRow q4 _ q13)))
                                    have q55 := Tropic.spot_intro q4 q14 15 (hnatCast N0) 6412307 rfl rfl
                                    have q56 := Tropic.spot_intro q4 q14 21 (Tropic.Op.sub q4 (hnatCast N0) q13) 6412307 rfl rfl
                                    have q57 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q13) Geo.N0_trigger)
                                    let q60 := Tropic.Step.zero q4
                                    have q63 := fun (q59 : Tropic.Good q4 true true q13) => have q61 := (Tropic.Step.of_zero q4 q12 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q12 q13 127 rfl) (@Tropic.Step.sign_zero q4 q13
                                      (@Tropic.Step.pow_even q4 q12 q13 64 rfl) q59)) :); (@Iff.mp (0 < q12) (¬Tropic.Good q4 true true q12) (Tropic.Op.ltNot q4 q60 q12) (@And.left _ _ Geo.n_trigger) q61 :)
                                    have q65 := fun (q53 : ¬Tropic.Cmp q4 q44 q13 (hnatCast N0)) => have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 15)))
                                      (Tropic.Lin.ofSmall _ _ true _ true _ _ q55 q53) (Tropic.Pack.spot (Nat.pow 6412307 21)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q56 q57) :);
                                      (Tropic.Lin.finish q4 q14 true q13 true (Tropic.Pack.spot (Nat.pow 6412307 18)) (Tropic.spot_intro q4 q14 18 q13 6412307 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 6412307 21)) (Tropic.Pack.spot (Nat.pow 6412307 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 6412307 15))) (Tropic.Pack.spot (Nat.pow 6412307 21)))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q58) 0 (@Tropic.checked q4 q14 _ 6412307 rfl rfl) q63 :)
                                    have q69 := fun (q66 : Tropic.Good q4 false false q13) => have q67 := (Tropic.Step.of_zero q4 q12 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q12 q13 127 rfl) q66) :);
                                      (@Iff.mp (0 < q12) (¬Tropic.Good q4 true true q12) (Tropic.Op.ltNot q4 q60 q12) (@And.left _ _ Geo.n_trigger) q67 :)
                                    have q71 := fun (q52 : Tropic.Good q4 true true q11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q65) q69 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q11 5 rfl)
                                      (@Tropic.Step.sign_zero q4 q11 (@Tropic.Step.pow_even q4 _ q11 3 rfl) q52))
                                    have q73 := fun (q47 : ¬Tropic.Cmp q4 q44 q11 (hnatCast J)) => have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 13)))
                                      (Tropic.Lin.ofSmall _ _ true _ true _ _ q46 q47) (Tropic.Pack.spot (Nat.pow 6412307 20)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q49 q50) :);
                                      (Tropic.Lin.finish q4 q14 true q11 true (Tropic.Pack.spot (Nat.pow 6412307 16)) (Tropic.spot_intro q4 q14 16 q11 6412307 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 6412307 20)) (Tropic.Pack.spot (Nat.pow 6412307 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 6412307 13))) (Tropic.Pack.spot (Nat.pow 6412307 20)))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q51) 0 (@Tropic.checked q4 q14 _ 6412307 rfl rfl) q71 :)
                                    have q76 := fun (q74 : Tropic.Good q4 false false q11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q65) q69 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q11 5 rfl) q74)
                                    have q77 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q73) q76
                                    have q78 := Tropic.Mag.ofPow _ _ _ _ q46 _ _ (Tropic.spot_intro q4 q14 14 q8 6412307 rfl rfl) _ rfl q77
                                    have q79 := Tropic.Mag.ofUnit _ _ q44 _ (Tropic.Mag.negUnit _ _ _ q78)
                                    have q80 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q45 3) _ (Tropic.Mag.times _ _ _ _ q79 1024)
                                    have q83 := fun (q81 : Tropic.Good q4 false false q8) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q73) q76 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q8 3 rfl) q81)
                                    have q90 := Tropic.Mag.ofUnit _ _ q44 _ (@Tropic.Mag.negUnit q4 q14 _ (@Tropic.Mag.ofPow q4 q14 _ _ q55 q11 _ (Tropic.spot_intro q4 q14 16 q11 6412307 rfl rfl) 6 rfl (@Tropic.Step.cmp_link q4 q44 q13 _
                                      (Classical.byContradiction q65) q69)))
                                    have q93 := fun (q91 : Tropic.Good q4 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q4 true true q12) (Tropic.Op.ltNot q4 q60 q12) (@And.left _ _ Geo.n_trigger) (Tropic.Step.of_zero q4 q12 true q91)
                                    have q94 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q14 17 q12 6412307 rfl rfl) _ _ (Tropic.spot_intro q4 q14 18 q13 6412307 rfl rfl) _ rfl q93
                                    have q95 := Tropic.Mag.ofUnit _ _ q44 _ (Tropic.Mag.negUnit _ _ _ q94)
                                    have q96 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q90 4096) _ (Tropic.Mag.times _ _ _ _ q95 24576)
                                    have q98 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q4 q14 q44 _ (@Tropic.Mag.ofPow q4 q14 q12 _ (Tropic.spot_intro q4 q14 17 q12 6412307 rfl rfl) _ _
                                      (@Tropic.spot_intro q4 q14 19 _ 6412307 rfl rfl) 1048576 rfl q93)) 3
                                    have q99 := Tropic.Mag.strong _ _ q44 _ _ _ q40 _ _ (Tropic.spot_intro q4 q14 12 q10 6412307 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q43
                                    have q100 := Tropic.spot_intro q4 q14 19 (q12 ^ 1048576 :) 6412307 rfl rfl
                                    have q102 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 22 _ 6412307 rfl rfl) q10 _
                                      (Tropic.spot_intro q4 q14 12 q10 6412307 rfl rfl) _ _ q100 (@Tropic.Op.subRow q4 _ q10)))
                                    have q103 := Tropic.spot_intro q4 q14 22 (Tropic.Op.sub q4 (q12 ^ 1048576) q10 :) 6412307 rfl rfl
                                    have q104 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q10) (@And.right _ _ Geo.n_trigger))
                                    have q107 := fun (q101 : (¬Tropic.Cmp q4 q44 q10 (q12 ^ 1048576) :)) => have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 19)))
                                      (Tropic.Lin.ofSmall _ _ true _ true _ _ q100 q101) (Tropic.Pack.spot (Nat.pow 6412307 22)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q103 q104) :);
                                      (Tropic.Lin.finish q4 q14 true q10 true (Tropic.Pack.spot (Nat.pow 6412307 12)) (Tropic.spot_intro q4 q14 12 q10 6412307 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 6412307 22)) (Tropic.Pack.spot (Nat.pow 6412307 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 6412307 19))) (Tropic.Pack.spot (Nat.pow 6412307 22)))) (Tropic.Lin.plus _ _ _ _ _ q102 _ q105) 0 (@Tropic.checked q4 q14 _ 6412307 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q60 q10)
                                      (@And.left _ _ (@Q_large _))) :)
                                    have q110 := fun (q108 : Tropic.Good q4 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q4 true true q10) (Tropic.Op.ltNot q4 q60 q10) (@And.left _ _ (@Q_large _))
                                      (Tropic.Step.of_zero q4 q10 true q108)
                                    have q111 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 12 q10 6412307 rfl rfl) _ _ q100 (Classical.byContradiction q107) q110 (Tropic.Mag.rootMark q4 q44)
                                    have q112 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q99 2) _ (Tropic.Mag.times _ _ _ _ q111 3)
                                    have q118 := Tropic.spot_intro q4 q14 9 (Tropic.Op.sub q4 (hlog H) q9) 6412307 rfl rfl
                                    have q119 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q9) (@And.right _ _ logH))
                                    have q137 := @Iff.mp _ (¬Tropic.Cmp q4 q44 q10 (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                    have q138 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6412307 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 11)))) (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6412307 11)) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                      (Nat.pow 6412307 13)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 14))))) 1024)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 6412307 14)) (Tropic.Pack.spot (Nat.pow 6412307 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 10))))) 1024) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6412307 15)) 6) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 16))))) 4096) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                      (Tropic.Pack.spot (Nat.pow 6412307 17)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 18))))) 24576)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6412307 17)) 1048576) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 19)))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 6412307 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 11)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6412307 19)) (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 6412307 12)))) 3))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6412307 15)) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 6412307 18)))) 24576) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6412307 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 16)))) 4096)
                                      (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6412307 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 10)))) 1024)))))) 6412307 rfl rfl
                                    have q171 := fun (q1 : ¬q2 ≤ hlog H) => have q86 := (fun (q84 : Tropic.Good q4 false false q7) => have q85 := (@Iff.mpr _ (Tropic.Good q4 true true q7) (Tropic.Op.leSub q4 q2 (hlog H))
                                      (Tropic.Step.of_zero _ _ true q84) :); (q1 q85 :) :); have q116 := (fun (q114 : ¬Tropic.Good q4 true false q7) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q4 q2 (hlog H))
                                      (@Tropic.Step.sign_cover q4 q7 q114)) :); have q117 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q14 7 q7 6412307 rfl rfl) (Classical.byContradiction q116) :);
                                      have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 6412307 7)) q117 (Tropic.Pack.spot (Nat.pow 6412307 9)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q118 q119) :); have q140 := (fun
                                      (q39 : Tropic.Promo q4 true q7 q2) => have q87 := (Tropic.Step.cmp_link _ q44 _ _ (Tropic.Step.promo_cmp _ _ _ _ q39) q86 :); have q88 := (Tropic.Mag.ofMul _ _ _ _
                                      (Tropic.spot_intro q4 q14 14 q8 6412307 rfl rfl) _ _ (Tropic.spot_intro q4 q14 6 q2 6412307 rfl rfl) _ _ (Tropic.spot_intro q4 q14 10 q9 6412307 rfl rfl) rfl
                                      (Tropic.Step.prod_nz q4 q8 q2 q9 rfl q83 q87) :); have q89 := (Tropic.Mag.ofUnit _ _ q44 _ (Tropic.Mag.negUnit _ _ _ q88) :); have q97 := (Tropic.Mag.plus _ _ _ _
                                      (Tropic.Mag.times _ _ _ _ q89 1024) _ q96 :); have q126 := (fun (q124 : ¬Tropic.Good q4 true false q2) => Tropic.Step.promo_sign _ _ _ _ q39 (Tropic.Step.sign_cover _ _ q124) :);
                                      have q127 := (Tropic.Step.prod_sign q4 q8 q2 q9 rfl false false (Tropic.Step.pow_even q4 (hnatCast J) q8 2 rfl) (Classical.byContradiction q126) :); have q129 := (fun
                                      (q123 : Tropic.Good q4 true true q9) => Tropic.Step.prod_nz q4 q8 q2 q9 rfl q83 q87 (Tropic.Step.sign_zero _ _ q127 q123) :); have q131 := (fun (q113 : ¬Tropic.Cmp q4 q44 q9 q2) =>
                                      have q121 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q14 6 q2 6412307 rfl rfl) q113 :); have q122 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q14 _ q9 _ q38)
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 6))) q121 :); (Tropic.Lin.finish q4 q14 true q9 true (Tropic.Pack.spot (Nat.pow 6412307 10)) (Tropic.spot_intro q4 q14 10 q9 6412307 rfl rfl)
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6412307 7)) (Tropic.Pack.spot (Nat.pow 6412307 8)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6412307 9)) (Tropic.Pack.spot (Nat.pow 6412307 10)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6412307 7)) (Tropic.Pack.spot
                                      (Nat.pow 6412307 9)))) (Tropic.Lin.plus _ _ _ _ _ q122 _ q120) 0 (@Tropic.checked q4 q14 _ 6412307 rfl rfl) q129 :) :); have q132 := (Tropic.Mag.weak _ _ _ _ _ _
                                      (Tropic.spot_intro q4 q14 10 q9 6412307 rfl rfl) _ _ (Tropic.spot_intro q4 q14 6 q2 6412307 rfl rfl) (Classical.byContradiction q131) (Tropic.Step.prod_nz q4 q8 q2 q9 rfl q83 q87)
                                      (Tropic.Mag.rootMark q4 q44) :); have q133 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q14 q44 _ (@Tropic.Mag.weak q4 q14 q44 q44 q11 _ (Tropic.spot_intro q4 q14 16 q11 6412307 rfl rfl) _ _ q46
                                      (Classical.byContradiction q73) q76 (Tropic.Mag.rootMark q4 q44)) 4096) _ (Tropic.Mag.times _ _ _ _ q132 1024) :); have q134 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q14 q44 _
                                      (@Tropic.Mag.weak q4 q14 q44 q44 q13 _ (Tropic.spot_intro q4 q14 18 q13 6412307 rfl rfl) _ _ q55 (Classical.byContradiction q65) q69 (Tropic.Mag.rootMark q4 q44)) 24576) _ q133 :);
                                      have q135 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q98 _ q112) _ q134 :); have q136 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q80 _ q97) _ q135 :);
                                      have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ (Tropic.spot_intro q4 q14 12 q10 6412307 rfl rfl) q137 q43 _ q136 q138 :); (Tropic.Mag.finish _ _ q139 :) :);
                                      have q141 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q14 6 q2 6412307 rfl rfl) q140 :); have q142 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q38) (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 6412307 6))) q141 :); have q147 := (fun (q145 : Tropic.Good q4 true true q7) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q4 q2 (hlog H)) q145) :); have q149 := (fun
                                      (q37 : ¬Tropic.Promo q4 false q7 q9) => have q143 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q14 10 q9 6412307 rfl rfl) q37 :); have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                      (Nat.pow 6412307 10)) q143 (Tropic.Pack.spot (Nat.pow 6412307 9)) (@Tropic.Lin.ofGood q4 q14 _ q7 _ _ _ q118 q119) :); (Tropic.Lin.finish q4 q14 true q7 true (Tropic.Pack.spot (Nat.pow 6412307 7))
                                      (Tropic.spot_intro q4 q14 7 q7 6412307 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6412307 7))
                                      (Tropic.Pack.spot (Nat.pow 6412307 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6412307 9))
                                      (Tropic.Pack.spot (Nat.pow 6412307 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 6)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 6412307 10)) (Tropic.Pack.spot (Nat.pow 6412307 9)))) (Tropic.Lin.plus _ _ _ _ _ q142 _ q144) 0 (@Tropic.checked q4 q14 _ 6412307 rfl rfl) q147 :) :);
                                      have q150 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q149) :); have q154 := (Tropic.Mag.ofUnit _ _ q44 _ (@Tropic.Mag.negUnit q4 q14 _ (@Tropic.Mag.ofMul q4 q14 q8 _
                                      (Tropic.spot_intro q4 q14 14 q8 6412307 rfl rfl) q2 _ (Tropic.spot_intro q4 q14 6 q2 6412307 rfl rfl) q9 _ (Tropic.spot_intro q4 q14 10 q9 6412307 rfl rfl) rfl
                                      (@Tropic.Step.cmp_link q4 q44 q7 q9 q150 q86))) :); have q155 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q154 1024) _ q96 :); have q161 := (fun (q153 : Tropic.Cmp q4 q44 q9 q2) =>
                                      have q156 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q14 q44 _ (@Tropic.Mag.weak q4 q14 q44 q44 q11 _ (Tropic.spot_intro q4 q14 16 q11 6412307 rfl rfl) _ _ q46 (Classical.byContradiction q73) q76
                                      (Tropic.Mag.rootMark q4 q44)) 4096) _ (@Tropic.Mag.times q4 q14 q44 _ (@Tropic.Mag.weak q4 q14 q44 q44 q9 _ (Tropic.spot_intro q4 q14 10 q9 6412307 rfl rfl) q2 _
                                      (Tropic.spot_intro q4 q14 6 q2 6412307 rfl rfl) q153 (@Tropic.Step.cmp_link q4 q44 q7 q9 q150 q86) (Tropic.Mag.rootMark q4 q44)) 1024) :); have q157 := (Tropic.Mag.plus _ _ _ _
                                      (@Tropic.Mag.times q4 q14 q44 _ (@Tropic.Mag.weak q4 q14 q44 q44 q13 _ (Tropic.spot_intro q4 q14 18 q13 6412307 rfl rfl) _ _ q55 (Classical.byContradiction q65) q69
                                      (Tropic.Mag.rootMark q4 q44)) 24576) _ q156 :); have q158 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q98 _ q112) _ q157 :); have q159 := (Tropic.Mag.plus _ _ _ _
                                      (Tropic.Mag.plus _ _ _ _ q80 _ q155) _ q158 :); have q160 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ (Tropic.spot_intro q4 q14 12 q10 6412307 rfl rfl) q137 q43 _ q159 q138 :);
                                      (Tropic.Mag.finish _ _ q160 :) :); have q162 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q14 6 q2 6412307 rfl rfl) q161 :); have q163 := (Tropic.Lin.plus _ _ _ _ _
                                      (@Tropic.Lin.ofZero q4 q14 _ q9 _ q38) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 6))) q162 :); have q165 := (fun (q152 : ¬Tropic.Good q4 true true q9) => Tropic.Lin.finish q4 q14 true q9 true
                                      (Tropic.Pack.spot (Nat.pow 6412307 10)) (Tropic.spot_intro q4 q14 10 q9 6412307 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 6412307 7)) (Tropic.Pack.spot (Nat.pow 6412307 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 6412307 9)) (Tropic.Pack.spot (Nat.pow 6412307 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 6))))
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6412307 7)) (Tropic.Pack.spot (Nat.pow 6412307 9)))) (Tropic.Lin.plus _ _ _ _ _ q163 _ q120) 0 (@Tropic.checked q4 q14 _ 6412307 rfl rfl) q152 :);
                                      have q167 := (fun (q36 : Tropic.Good q4 true false q2) => have q151 := (Tropic.Step.prod_sign q4 q8 q2 q9 rfl false false (Tropic.Step.pow_even q4 (hnatCast J) q8 2 rfl) q36 :);
                                      have q166 := (Tropic.Step.sign_zero _ _ q151 (Classical.byContradiction q165) :); (Tropic.Step.cmp_link _ q44 _ _ q150 q86 q166 :) :); have q169 := (fun (q29 : Tropic.Good q4 true false (hlog 2)) =>
                                      have q32 := (Tropic.Step.prod_sign q4 (hnatCast J) (hlog 2) (hnatCast J * hlog 2) rfl false false (trop_hnatCast J) q29 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 6412307 5))
                                      (Tropic.Lin.ofGood _ _ _ q2 false _ _ q31 q32) (Tropic.Pack.spot (Nat.pow 6412307 4)) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q33 q34) :); (Tropic.Lin.finish q4 q14 true q2 false (Tropic.Pack.spot
                                      (Nat.pow 6412307 6)) (Tropic.spot_intro q4 q14 6 q2 6412307 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6412307 4)) (Tropic.Pack.spot
                                      (Nat.pow 6412307 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6412307 5)) (Tropic.Pack.spot (Nat.pow 6412307 4))))
                                      (Tropic.Lin.plus _ _ _ _ _ q30 _ q35) 0 (@Tropic.checked q4 q14 _ 6412307 rfl rfl) q167 :) :);
                                      (Tropic.Lin.finish q4 q14 true (hlog 2) false (Tropic.Pack.spot (Nat.pow 6412307 3)) (@Tropic.spot_intro _ _ 3 _ 6412307 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                         (Tropic.Pack.spot (Nat.pow 6412307 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6412307 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6412307 2))
                                         (Tropic.Pack.spot (Nat.pow 6412307 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6412307 0))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6412307 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 6412307 2))))) q28 0 (@Tropic.checked q4 q14 _ 6412307 rfl rfl) q169 :)
                                    exact Classical.byContradiction q171)
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : (Cash.Proof.Setup (Hy ℝ)) := { f := instFieldHy, o := instLinearOrderHy, h := q2 }
     have q4 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q3 H) (@Cash.Proof.normAtom (Hy ℝ) q3 (hlog H))
     have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Hy ℝ) q3) (@Cash.Proof.azl (Hy ℝ) q3 Cash.Proof.z)
     have q6 := @Cash.Proof.azr (Hy ℝ) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 1 Cash.Proof.eps))
     have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q3 H) q5 q6
     have q8 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 (@And.left _ _ logH)
     have q9 := @Cash.Proof.cLeaf (Hy ℝ) q3 (Cash.Proof.pre H 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q3 H) q9
     have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q3 (hnatCast M)) q10 (@Cash.Proof.aj _ _ _ _)
     have q13 := @Cash.Proof.cLeaf (Hy ℝ) q3 (Cash.Proof.pre (hnatCast M) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q14 := @Cash.Proof.cLeaf (Hy ℝ) q3 (Cash.Proof.pre H 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q15 := Cash.Proof.both _ _ _ _ _ _ _ q13 q14 (@Cash.Proof.azl (Hy ℝ) q3 Cash.Proof.z)
     have q16 := @Cash.Proof.normAtom (Hy ℝ) q3 (hlog (hnatCast M))
     have q17 := @Cash.Proof.cLeaf (Hy ℝ) q3 (Cash.Proof.pre (hlog (hnatCast M)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q18 := @Cash.Proof.ajs (Hy ℝ) q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (hlog H) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog (hnatCast M)) 1 Cash.Proof.eps))
     have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Hy ℝ) q3 (hlog H)) (Cash.Proof.normNeg _ _ _ q16 q17) q18
     have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 e
     have q21 := @Cash.Proof.cLeaf (Hy ℝ) q3 (Cash.Proof.pre (hlog (hnatCast M)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q22 := @Cash.Proof.cLeaf (Hy ℝ) q3 (Cash.Proof.pre (hlog H) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q23 := Cash.Proof.both _ _ _ _ _ _ _ q21 q22 (@Cash.Proof.azl (Hy ℝ) q3 Cash.Proof.z)
     have q24 := @Cash.Proof.cLeaf (Hy ℝ) q3 (Cash.Proof.pre (hlog H) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q25 := Cash.Proof.both _ _ _ _ _ _ _ q17 q24 (@Cash.Proof.azl (Hy ℝ) q3 Cash.Proof.z)
     have q26 := Cash.L.negD _ _ 6 q25 (Cash.L.negD _ _ 5 q23 (Cash.L.packD _ _ q20))
     have q28 := fun (q1 : ¬hnatCast M ≤ H) => have q12 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 (Cash.Proof.negLE _ _ _ q1) :);
       (Cash.L.OrderBox.conflict _ _ _ _ _ _ q4 (@Cash.L.linkGiven _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normAtom _ _ _)) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _))
          (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _)) 1 _ 2 5 (Cash.L.packD _ _ q8) (@Cash.L.topD _ _ _) (Cash.L.negD _ _ 1 q15 (Cash.L.packD _ _ q12)) q26 rfl :)
     exact Classical.byContradiction q28)

theorem gap : H^10000 ≤ hexp ((N0 : ℝˢ)^40) := by
  have e : 10000 * hlog H ≤ (N0 : ℝˢ)^40 := by (set_option backward.isDefEq.respectTransparency false in
                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                                                let q3 : (Obj.El (fixed ℝ)) := hnatCast N0 ^ 40
                                                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                let q7 := Tropic.Step.one q6
                                                have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                                let q10 := Tropic.Step.two q6
                                                let q11 := Q 510000000
                                                let q12 : (Hy ℝ) := hnatCast J
                                                have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                let q14 := hlog 2
                                                let q15 := q12 * q14
                                                let q16 := hlog (hnatCast M)
                                                let q17 : (Hy ℝ) := hnatCast Geo.n
                                                let q18 := q17 ^ 128
                                                let q19 : (Tropic.Basis q6) := { base := 11034645, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q11) (Tropic.fork q6 2 (fun h =>
                                                                                   hnatCast N0) (Tropic.fork q6 3 (fun h => q3) fun h => q12))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q14) (Tropic.fork q6 6 (fun h => q15) fun h =>
                                                                                   q12 ^ 4)) (Tropic.fork q6 8 (fun h => q16) (Tropic.fork q6 9 (fun h => q12 ^ 4 * q16) fun h => q17)))) (Tropic.fork q6 16 (Tropic.fork q6 13
                                                  (Tropic.fork q6 11 (fun h => q18) (Tropic.fork q6 12 (fun h => hnatCast N0 ^ 6) fun h => q17 ^ 1048576)) (Tropic.fork q6 14 (fun h => Tropic.Op.sub q6 (hnatCast N0) q18) (Tropic.fork q6 15
                                                  (fun h => Tropic.Op.sub q6 q16 q15) fun h => 10000 * hlog H))) (Tropic.fork q6 19 (Tropic.fork q6 17 (fun h => hlog H) (Tropic.fork q6 18 (fun h => Tropic.Op.sub q6 (10000 * hlog H) q3)
                                                  fun h => Tropic.Op.sub q6 (hlog H) (q12 ^ 4 * q16))) (Tropic.fork q6 20 (fun h => Tropic.Op.sub q6 (q17 ^ 1048576) q11) (Tropic.fork q6 21 (fun h => Tropic.Op.sub q6 q14 q7) fun h =>
                                                  Tropic.Op.sub q6 q12 (hnatCast N0 ^ 6))))) }
                                                have q20 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q19 0 q7 11034645 rfl rfl)
                                                have q21 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q20)
                                                have q22 := Tropic.spot_intro q6 q19 2 (hnatCast N0) 11034645 rfl rfl
                                                have q24 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 14 _ 11034645 rfl rfl) q18 _
                                                  (Tropic.spot_intro q6 q19 11 q18 11034645 rfl rfl) _ _ q22 (@Tropic.Op.subRow q6 _ q18)))
                                                have q25 := Tropic.spot_intro q6 q19 14 (Tropic.Op.sub q6 (hnatCast N0) q18) 11034645 rfl rfl
                                                have q26 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q18) Geo.N0_trigger)
                                                let q29 := Tropic.Step.zero q6
                                                have q32 := fun (q28 : Tropic.Good q6 true true q18) => have q30 := (Tropic.Step.of_zero q6 q17 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q17 q18 127 rfl) (@Tropic.Step.sign_zero q6 q18
                                                  (@Tropic.Step.pow_even q6 q17 q18 64 rfl) q28)) :); (@Iff.mp (0 < q17) (¬Tropic.Good q6 true true q17) (Tropic.Op.ltNot q6 q29 q17) (@And.left _ _ Geo.n_trigger) q30 :)
                                                have q34 := fun (q23 : ¬Tropic.Cmp q6 q10 q18 (hnatCast N0)) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 2)))
                                                  (Tropic.Lin.ofSmall _ _ true _ true _ _ q22 q23) (Tropic.Pack.spot (Nat.pow 11034645 14)) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q25 q26) :);
                                                  (Tropic.Lin.finish q6 q19 true q18 true (Tropic.Pack.spot (Nat.pow 11034645 11)) (Tropic.spot_intro q6 q19 11 q18 11034645 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11034645 14)) (Tropic.Pack.spot (Nat.pow 11034645 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 2))))) (Tropic.Pack.plus
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 2))) (Tropic.Pack.spot (Nat.pow 11034645 14)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q27) 0
                                                     (@Tropic.checked q6 q19 _ 11034645 rfl rfl) q32 :)
                                                have q38 := fun (q35 : Tropic.Good q6 false false q18) => have q36 := (Tropic.Step.of_zero q6 q17 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q17 q18 127 rfl) q35) :);
                                                  (@Iff.mp (0 < q17) (¬Tropic.Good q6 true true q17) (Tropic.Op.ltNot q6 q29 q17) (@And.left _ _ Geo.n_trigger) q36 :)
                                                have q39 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q38
                                                have q40 := Tropic.Mag.ofPow _ _ _ _ q22 _ _ (Tropic.spot_intro q6 q19 3 q3 11034645 rfl rfl) _ rfl q39
                                                have q41 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q40)
                                                have q44 := Tropic.spot_intro q6 q19 15 (Tropic.Op.sub q6 q16 q15) 11034645 rfl rfl
                                                have q45 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q16 q15) (@And.right _ _ logM))
                                                have q50 := Tropic.spot_intro q6 q19 16 (10000 * hlog H) 11034645 rfl rfl
                                                have q51 := Tropic.spot_intro q6 q19 17 (hlog H) 11034645 rfl rfl
                                                have q52 := Tropic.Op.scaleMul q6 10000 (hlog H) (10000 * hlog H) 1 10000 rfl (Tropic.Op.castRow q6 10000)
                                                have q53 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q50 _ _ q51 _ _ q52)
                                                have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 18 _ 11034645 rfl rfl) q3 _
                                                  (Tropic.spot_intro q6 q19 3 q3 11034645 rfl rfl) _ _ q50 (@Tropic.Op.subRow q6 _ q3))) _ (@Tropic.Lin.rzTimes q6 q19 _ (@Tropic.Lin.radd q6 q19 _ _
                                                  (@Tropic.spot_intro q6 q19 19 _ 11034645 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 9 _ 11034645 rfl rfl) _ _ q51 (@Tropic.Op.subRow q6 _ _)) 10000)
                                                have q55 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzPlus _ _ _ q53 _ q54)
                                                have q62 := Tropic.spot_intro q6 q19 19 (Tropic.Op.sub q6 (hlog H) (q12 ^ 4 * q16) :) 11034645 rfl rfl
                                                have q63 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) (@And.right _ _ logH))
                                                have q64 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 19))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q62 q63) 10000
                                                have q68 := fun (q66 : Tropic.Good q6 true true q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q38 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q3 39 rfl)
                                                  (@Tropic.Step.sign_zero q6 q3 (@Tropic.Step.pow_even q6 _ q3 20 rfl) q66))
                                                have q80 := fun (q78 : Tropic.Good q6 false false q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q38 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q3 39 rfl) q78)
                                                have q87 := Tropic.spot_intro q6 q19 7 (q12 ^ 4 :) 11034645 rfl rfl
                                                have q97 := fun (q95 : Tropic.Good q6 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q6 true true q17) (Tropic.Op.ltNot q6 q29 q17) (@And.left _ _ Geo.n_trigger)
                                                  (Tropic.Step.of_zero q6 q17 true q95)
                                                have q98 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q19 10 q17 11034645 rfl rfl) _ _ (Tropic.spot_intro q6 q19 11 q18 11034645 rfl rfl) _ rfl q97
                                                have q99 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q98)
                                                have q100 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q6 q19 q10 _ (@Tropic.Mag.ofPow q6 q19 _ _ q22 _ _ (@Tropic.spot_intro q6 q19 12 _ 11034645 rfl rfl) 6 rfl q39)) 20480
                                                have q101 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q99 40960) _ q100
                                                have q103 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q6 q19 q10 _ (@Tropic.Mag.ofPow q6 q19 q17 _ (Tropic.spot_intro q6 q19 10 q17 11034645 rfl rfl) _ _
                                                  (@Tropic.spot_intro q6 q19 13 _ 11034645 rfl rfl) 1048576 rfl q97)) 5
                                                have q104 := Tropic.Mag.strong _ _ q10 _ _ _ (Tropic.spot_intro q6 q19 0 q7 11034645 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q11 11034645 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                  (@Q_large _))) q9
                                                have q105 := Tropic.Mag.plus _ _ _ _ q103 _ (Tropic.Mag.times _ _ _ _ q104 4)
                                                have q106 := Tropic.spot_intro q6 q19 13 (q17 ^ 1048576 :) 11034645 rfl rfl
                                                have q108 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 20 _ 11034645 rfl rfl) q11 _
                                                  (Tropic.spot_intro q6 q19 1 q11 11034645 rfl rfl) _ _ q106 (@Tropic.Op.subRow q6 _ q11)))
                                                have q109 := Tropic.spot_intro q6 q19 20 (Tropic.Op.sub q6 (q17 ^ 1048576) q11 :) 11034645 rfl rfl
                                                have q110 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q11) (@And.right _ _ Geo.n_trigger))
                                                have q113 := fun (q107 : (¬Tropic.Cmp q6 q10 q11 (q17 ^ 1048576) :)) => have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 13)))
                                                  (Tropic.Lin.ofSmall _ _ true _ true _ _ q106 q107) (Tropic.Pack.spot (Nat.pow 11034645 20)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q109 q110) :);
                                                  (Tropic.Lin.finish q6 q19 true q11 true (Tropic.Pack.spot (Nat.pow 11034645 1)) (Tropic.spot_intro q6 q19 1 q11 11034645 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11034645 20)) (Tropic.Pack.spot (Nat.pow 11034645 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 13))))) (Tropic.Pack.plus
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 13))) (Tropic.Pack.spot (Nat.pow 11034645 20)))) (Tropic.Lin.plus _ _ _ _ _ q108 _ q111) 0
                                                     (@Tropic.checked q6 q19 _ 11034645 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 q29 q11) (@And.left _ _ (@Q_large _))) :)
                                                have q116 := fun (q114 : Tropic.Good q6 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 q29 q11) (@And.left _ _ (@Q_large _))
                                                  (Tropic.Step.of_zero q6 q11 true q114)
                                                have q117 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 1 q11 11034645 rfl rfl) _ _ q106 (Classical.byContradiction q113) q116 (Tropic.Mag.rootMark q6 q10)
                                                have q118 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q117 5) _ (@Tropic.Mag.times q6 q19 q10 _ (@Tropic.Mag.weak q6 q19 q10 q10 q18 _
                                                  (Tropic.spot_intro q6 q19 11 q18 11034645 rfl rfl) _ _ q22 (Classical.byContradiction q34) q38 (Tropic.Mag.rootMark q6 q10)) 40960)
                                                have q122 := Tropic.spot_intro q6 q19 21 (Tropic.Op.sub q6 q14 q7) 11034645 rfl rfl
                                                have q123 := @Iff.mp (q14 ≤ 1) (Tropic.Good q6 true true (Tropic.Op.sub q6 q14 q7)) (Tropic.Op.leSub q6 q14 q7) (@And.right _ _ hlog_two)
                                                have q136 := Tropic.spot_intro q6 q19 12 ((hnatCast N0 ^ 6 : (Hy ℝ)) :) 11034645 rfl rfl
                                                have q138 := Tropic.spot_intro q6 q19 22 (Tropic.Op.sub q6 q12 (hnatCast N0 ^ 6) :) 11034645 rfl rfl
                                                have q139 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q12 _) jtr)
                                                have q150 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q11 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                have q151 := Tropic.checked q6 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11034645 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 0)))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 0))) 4091) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11034645 2)) 40) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 3))))) 4096) (Tropic.Pack.times (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11034645 4)) (Tropic.Pack.spot (Nat.pow 11034645 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 6)))) 4096))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11034645 4)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 7)))) 4096)
                                                  (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11034645 7)) (Tropic.Pack.spot (Nat.pow 11034645 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 11034645 9)))) 4096)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11034645 10)) 128) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 11034645 11))))) 40960) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11034645 2)) 6) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 11034645 12)))) 20480)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                  (Nat.pow 11034645 10)) 1048576) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 13)))) 5) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11034645 1)) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 11034645 0)))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11034645 13)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 11034645 1)))) 5) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11034645 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 11)))) 40960)))
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11034645 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 3)))) 4096)
                                                  (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11034645 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 8)))) 4096)) (Tropic.Pack.plus (Tropic.Pack.times
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11034645 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 5)))) 4096) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 11034645 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 4)))) 20480)))))) 11034645 rfl rfl
                                                have q153 := fun (q1 : ¬10000 * hlog H ≤ q3) => have q58 := (fun (q56 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 (10000 * hlog H) q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q3)
                                                  (@Tropic.Step.sign_cover q6 _ q56)) :); have q59 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ (@Tropic.spot_intro q6 q19 18 _ 11034645 rfl rfl) (Classical.byContradiction q58) :);
                                                  have q60 := (Tropic.Lin.plus _ _ _ _ _ q55 (Tropic.Pack.spot (Nat.pow 11034645 18)) q59 :); have q70 := (fun (q49 : (¬Tropic.Promo q6 true q3 (q12 ^ 4 * q16) :)) =>
                                                  have q61 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 9))) (@Tropic.Lin.ofNotPromo q6 q19 q3 _ _ _
                                                  (@Tropic.spot_intro q6 q19 9 _ 11034645 rfl rfl) q49) 10000 :); have q65 := (Tropic.Lin.plus _ _ _ _ _ q60 _ (Tropic.Lin.plus _ _ _ _ _ q61 _ q64) :); (Tropic.Lin.finish q6 q19 true q3 true
                                                  (Tropic.Pack.spot (Nat.pow 11034645 3)) (Tropic.spot_intro q6 q19 3 q3 11034645 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11034645 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11034645 17)) 10000)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11034645 18)) (Tropic.Pack.spot (Nat.pow 11034645 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 16)))))
                                                  (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11034645 19)) (Tropic.Pack.spot (Nat.pow 11034645 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 11034645 17)))) 10000))) (Tropic.Pack.spot (Nat.pow 11034645 18))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 9))) 10000)
                                                  (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 19))) 10000))) q65 0 (@Tropic.checked q6 q19 _ 11034645 rfl rfl) q68 :) :); have q73 := (fun
                                                  (q48 : Tropic.Good q6 true true q16) => have q71 := (Tropic.Step.prod_sign q6 (q12 ^ 4 :) q16 (q12 ^ 4 * q16 :) rfl false true (Tropic.Step.pow_even q6 q12 (q12 ^ 4 :) 2 rfl) q48 :);
                                                  (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q70) q71 :) :); have q75 := (fun (q42 : ¬Tropic.Promo q6 true q16 q15) => have q43 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                  (Tropic.spot_intro q6 q19 6 q15 11034645 rfl rfl) q42 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 6))) q43 (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 11034645 15))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q44 q45) :); have q47 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q19 _ q16 _
                                                  (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 15 _ 11034645 rfl rfl) q15 _ (Tropic.spot_intro q6 q19 6 q15 11034645 rfl rfl) q16 _ (Tropic.spot_intro q6 q19 8 q16 11034645 rfl rfl)
                                                  (@Tropic.Op.subRow q6 q16 q15))) _ q46 :); (Tropic.Lin.finish q6 q19 true q16 true (Tropic.Pack.spot (Nat.pow 11034645 8)) (Tropic.spot_intro q6 q19 8 q16 11034645 rfl rfl) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11034645 15)) (Tropic.Pack.spot (Nat.pow 11034645 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 8))))
                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 15))))) q47 0
                                                  (@Tropic.checked q6 q19 _ 11034645 rfl rfl) q73 :) :); have q76 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q75) :); have q82 := (fun
                                                  (q77 : Tropic.Good q6 false false q16) => Tropic.Step.cmp_link _ q10 _ _ (@Tropic.Step.promo_cmp q6 q3 _ _ (Classical.byContradiction q70)) q80
                                                  (@Tropic.Step.prod_right q6 _ q16 _ rfl q77) :); have q83 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q19 4 q12 11034645 rfl rfl) _ _
                                                  (Tropic.spot_intro q6 q19 5 q14 11034645 rfl rfl) _ _ (Tropic.spot_intro q6 q19 6 q15 11034645 rfl rfl) rfl (Tropic.Step.cmp_link _ q10 _ _ q76 q82) :); have q84 := (Tropic.Mag.times _ _ _ _
                                                  (Tropic.Mag.ofUnit _ _ q10 _ q83) 4096 :); have q85 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q41 4096) _ q84 :); have q86 := (Tropic.Mag.plus _ _ _ _
                                                  (Tropic.Mag.times _ _ _ _ q21 4091) _ q85 :); have q90 := (fun (q88 : Tropic.Good q6 false false q12) => Tropic.Step.cmp_link _ q10 _ _ (@Tropic.Step.promo_cmp q6 q3 _ _
                                                  (Classical.byContradiction q70)) q80 (@Tropic.Step.prod_left q6 _ q16 _ rfl (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 q12 _ 3 rfl) q88)) :); have q91 := (Tropic.Mag.ofPow _ _ _ _
                                                  (Tropic.spot_intro q6 q19 4 q12 11034645 rfl rfl) _ _ q87 _ rfl q90 :); have q92 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q91) 4096 :);
                                                  have q93 := (Tropic.Mag.ofUnit _ _ q10 _ (@Tropic.Mag.ofMul q6 q19 _ _ q87 q16 _ (Tropic.spot_intro q6 q19 8 q16 11034645 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 9 _ 11034645 rfl rfl) rfl
                                                  (@Tropic.Step.cmp_link q6 q10 q3 _ (@Tropic.Step.promo_cmp q6 q3 _ _ (Classical.byContradiction q70)) q80)) :); have q94 := (Tropic.Mag.plus _ _ _ _ q92 _
                                                  (Tropic.Mag.times _ _ _ _ q93 4096) :); have q102 := (Tropic.Mag.plus _ _ _ _ q86 _ (Tropic.Mag.plus _ _ _ _ q94 _ q101) :); have q119 := (Tropic.Mag.plus _ _ _ _
                                                  (@Tropic.Mag.times q6 q19 q10 _ (@Tropic.Mag.weak q6 q19 q10 q10 q3 _ (Tropic.spot_intro q6 q19 3 q3 11034645 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 9 _ 11034645 rfl rfl)
                                                  (@Tropic.Step.promo_cmp q6 q3 _ _ (Classical.byContradiction q70)) q80 (Tropic.Mag.rootMark q6 q10)) 4096) _ (@Tropic.Mag.times q6 q19 q10 _ (@Tropic.Mag.weak q6 q19 q10 q10 q16 _
                                                  (Tropic.spot_intro q6 q19 8 q16 11034645 rfl rfl) q15 _ (Tropic.spot_intro q6 q19 6 q15 11034645 rfl rfl) q76 q82 (Tropic.Mag.rootMark q6 q10)) 4096) :); have q129 := (fun
                                                  (q126 : Tropic.Good q6 true true q14) => have q127 := (Tropic.Step.prod_sign q6 q12 q14 q15 rfl false true (trop_hnatCast J) q126 :); (Tropic.Step.promo_sign _ _ _ _
                                                  (Classical.byContradiction q75) q127 :) :); have q131 := (fun (q120 : ¬Tropic.Cmp q6 q10 q14 q7) => have q121 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                  (Tropic.spot_intro q6 q19 0 q7 11034645 rfl rfl) q120 :); have q124 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 0))) q121 (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 11034645 21))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q122 q123) :); have q125 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q19 _ q14 _
                                                  (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 21 _ 11034645 rfl rfl) q7 _ (Tropic.spot_intro q6 q19 0 q7 11034645 rfl rfl) q14 _ (Tropic.spot_intro q6 q19 5 q14 11034645 rfl rfl)
                                                  (@Tropic.Op.subRow q6 q14 q7))) _ q124 :); (Tropic.Lin.finish q6 q19 true q14 true (Tropic.Pack.spot (Nat.pow 11034645 5)) (Tropic.spot_intro q6 q19 5 q14 11034645 rfl rfl) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11034645 21)) (Tropic.Pack.spot (Nat.pow 11034645 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 5))))
                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 21))))) q125 0
                                                  (@Tropic.checked q6 q19 _ 11034645 rfl rfl) q129 :) :); have q134 := (fun (q132 : Tropic.Good q6 false false q14) => Tropic.Step.cmp_link _ q10 _ _ q76 q82
                                                  (Tropic.Step.prod_right q6 q12 q14 q15 rfl q132) :); have q135 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 5 q14 11034645 rfl rfl) _ _
                                                  (Tropic.spot_intro q6 q19 0 q7 11034645 rfl rfl) (Classical.byContradiction q131) q134 (Tropic.Mag.rootMark q6 q10) :); have q144 := (fun (q142 : Tropic.Good q6 true true q12) =>
                                                  Tropic.Step.cmp_link _ q10 _ _ (@Tropic.Step.promo_cmp q6 q3 _ _ (Classical.byContradiction q70)) q80 (@Tropic.Step.prod_left q6 _ q16 _ rfl (@Iff.mpr _ _
                                                  (@Tropic.Step.pow_zero_link q6 q12 _ 3 rfl) (@Tropic.Step.sign_zero q6 q12 (trop_hnatCast J) q142))) :); have q146 := (fun (q137 : (¬Tropic.Cmp q6 q10 q12 (hnatCast N0 ^ 6) :)) =>
                                                  have q140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 12))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q136 q137) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 11034645 22))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q138 q139) :); have q141 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q19 _ q12 _ (@Tropic.Lin.radd q6 q19 _ _
                                                  (@Tropic.spot_intro q6 q19 22 _ 11034645 rfl rfl) _ _ q136 q12 _ (Tropic.spot_intro q6 q19 4 q12 11034645 rfl rfl) (@Tropic.Op.subRow q6 q12 _))) _ q140 :);
                                                  (Tropic.Lin.finish q6 q19 true q12 true (Tropic.Pack.spot (Nat.pow 11034645 4)) (Tropic.spot_intro q6 q19 4 q12 11034645 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 11034645 22)) (Tropic.Pack.spot (Nat.pow 11034645 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 11034645 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11034645 22))))) q141 0 (@Tropic.checked q6 q19 _ 11034645 rfl rfl) q144 :) :);
                                                  have q147 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 4 q12 11034645 rfl rfl) _ _ q136 (Classical.byContradiction q146) q90 (Tropic.Mag.rootMark q6 q10) :);
                                                  have q148 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q135 4096) _ (Tropic.Mag.times _ _ _ _ q147 20480) :); have q149 := (Tropic.Mag.plus _ _ _ _
                                                  (Tropic.Mag.plus _ _ _ _ q105 _ q118) _ (Tropic.Mag.plus _ _ _ _ q119 _ q148) :); have q152 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 0 q7 11034645 rfl rfl) _ _
                                                  (Tropic.spot_intro q6 q19 1 q11 11034645 rfl rfl) q150 q9 _ (Tropic.Mag.plus _ _ _ _ q102 _ q149) q151 :); (Tropic.Mag.finish _ _ q152 :)
                                                exact Classical.byContradiction q153)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := fixed ℝ
   let q3 : (Hy ℝ) := hnatCast N0
   let q4 := q3 ^ 40
   let q5 := hexp q4
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q6 }
   have q8 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 H) (@Cash.Proof.normAtom (Obj.El q2) q7 (hlog H))
   let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 2 Cash.Proof.eps)
   have q10 := @Cash.L.linkAtom (Obj.El q2) q7 Cash.L.HRules.hyperLaw q9
   have q11 := Cash.Proof.preB H _ _ _ 1 1 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
   let q13 := Cash.Proof.pre (hlog H) 1 Cash.Proof.eps
   have q14 := @Cash.Proof.aLeaf (Obj.El q2) q7 q13 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q15 := @Cash.Proof.cLeaf (Obj.El q2) q7 q13 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q16 := Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps
   let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
   have q18 := Cash.Proof.left0 _ _ _ _ _ q15 (@Cash.Proof.azl (Obj.El q2) q7 q17)
   have q19 := Cash.L.packD _ _ (Cash.L.sqLinked _ _ _ _ _ _ q8 q10 q12 q14 q18)
   have q20 := @Cash.Proof.cLeaf (Obj.El q2) q7 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q21 := Cash.Proof.both _ _ _ _ _ _ _ q15 q20 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q13) rfl
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q16) rfl
   have q24 := Cash.Proof.mulL _ _ _ _ _ _ q22 q23 (@Cash.Proof.aj _ _ _ _)
   have q25 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos (Obj.El q2) q7 (⟨1, 0, 1⟩) rfl) q24 (Cash.L.negD _ _ 4 q21 q19)
   let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   have q27 := @Cash.L.unpackD (Obj.El q2) q7 (Cash.Proof.node q26 (Cash.Proof.leaf ⟨0, 1, 1⟩ q16)) Cash.Proof.Kind.eq q25
   have q28 := Cash.Proof.preB q3 _ _ _ 2 2 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
   have q30 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.powDouble _ _ q3 1 _ _ (@Cash.Proof.normPowOne _ _ q3 _ (@Cash.Proof.normAtom _ _ q3)) (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _ (@Cash.Proof.preB _ _ q3 _ _ _ 1 1 (@Cash.Proof.epsL
     (Obj.El q2) q7 Cash.Proof.eps)) rfl)) q29
   have q31 := Cash.Proof.preB q3 _ _ _ 4 1 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
   have q33 := Cash.Proof.powSucc _ _ _ _ _ q30 (@Cash.Proof.normAtom (Obj.El q2) q7 q3) q32
   have q34 := Cash.Proof.preB q3 _ _ _ 5 5 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
   have q36 := Cash.Proof.preB q3 _ _ _ 10 10 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
   have q38 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q33 q35) q37
   have q39 := Cash.Proof.preB q3 _ _ _ 20 20 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
   have q41 := @Cash.Proof.cLeaf (Obj.El q2) q7 q13 (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) rfl
   have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul _ _ _ _ _ q26 _ (@Cash.Proof.normNat _ _ 10000) (@Cash.Proof.normAtom (Obj.El q2) q7 (hlog H)) (@Cash.Proof.mLeaf _ _ _ q13 q13 _ _ _ (@Cash.Proof.epsL _ _ q13) rfl)) q41
   have q43 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q38 q40) q42 (@Cash.Proof.aj _ _ _ _)
   have q44 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q43 e
   have q45 := @Cash.Proof.hpos (Obj.El q2) q7 (⟨1, 0, 8191⟩) rfl
   let q46 := Cash.Proof.pre q3 40 Cash.Proof.eps
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 8191⟩) (⟨1, 0, 8191⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q46) rfl
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 10000, 0⟩) (⟨1, 0, 8191⟩) (⟨0, 625, 511⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q13) rfl
   have q49 := Cash.Proof.mulL _ _ _ _ _ _ q47 q48 (@Cash.Proof.aj _ _ _ _)
   have q50 := Cash.Proof.hmul _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q44)) q45 q49
   let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 39 Cash.Proof.eps)
   have q52 := @Cash.L.linkAtom (Obj.El q2) q7 Cash.L.HRules.hyperLaw q51
   let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 78 Cash.Proof.eps)
   have q54 := @Cash.L.linkAtom (Obj.El q2) q7 Cash.L.HRules.hyperLaw q53
   have q55 := Cash.Proof.preB H _ _ _ 39 39 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q55 rfl
   let q57 := Cash.Proof.pre (Cash.L.Lg q51) 1 Cash.Proof.eps
   have q58 := @Cash.Proof.aLeaf (Obj.El q2) q7 q57 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q59 := @Cash.Proof.cLeaf (Obj.El q2) q7 q57 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q60 := Cash.Proof.pre (Cash.L.Lg q53) 1 Cash.Proof.eps
   let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
   have q62 := Cash.Proof.left0 _ _ _ _ _ q59 (@Cash.Proof.azl (Obj.El q2) q7 q61)
   have q63 := Cash.L.packD _ _ (Cash.L.sqLinked _ _ _ _ _ _ q52 q54 q56 q58 q62)
   have q64 := @Cash.Proof.cLeaf (Obj.El q2) q7 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q65 := Cash.Proof.both _ _ _ _ _ _ _ q59 q64 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q57) (@Eq.refl Bool true)
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q60) rfl
   let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
   let q69 := Cash.Proof.leaf ⟨0, 1, 1⟩ q60
   have q70 := Cash.Proof.mulL _ _ _ _ _ _ q66 q67 (@Cash.Proof.aj (Obj.El q2) q7 q68 q69)
   have q71 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos (Obj.El q2) q7 (⟨1, 0, 1⟩) rfl) q70 (Cash.L.negD _ _ 4 q65 q63)
   have q72 := @Cash.L.unpackD (Obj.El q2) q7 (Cash.Proof.node q68 q69) Cash.Proof.Kind.eq q71
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 31⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q57) rfl
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 31⟩) (⟨0, 1, 63⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q60) rfl
   let q75 := Cash.Proof.leaf ⟨1, 0, 31⟩ q57
   let q76 := Cash.Proof.leaf ⟨0, 1, 63⟩ q60
   have q77 := Cash.Proof.mulL _ _ _ _ _ _ q73 q74 (@Cash.Proof.aj (Obj.El q2) q7 q75 q76)
   let q79 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 625 Cash.Proof.eps)
   let q80 := Cash.Proof.pre (Cash.L.Lg q79) 1 Cash.Proof.eps
   let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 624 Cash.Proof.eps)
   let q82 := Cash.Proof.pre (Cash.L.Lg q81) 1 Cash.Proof.eps
   let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q82
   let q84 := Cash.Proof.node (Cash.Proof.node q26 (Cash.Proof.leaf ⟨0, 1, 0⟩ q80)) q83
   have q85 := @Cash.L.linkAtom (Obj.El q2) q7 Cash.L.HRules.hyperLaw q81
   have q86 := @Cash.L.linkAtom (Obj.El q2) q7 Cash.L.HRules.hyperLaw q79
   have q87 := Cash.Proof.preB H _ _ _ 624 1 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q87 rfl
   have q89 := @Cash.Proof.cLeaf (Obj.El q2) q7 q82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q90 := @Cash.Proof.cLeaf (Obj.El q2) q7 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q91 := Cash.Proof.leaf ⟨1, 0, 0⟩ q80
   have q92 := Cash.Proof.left0 _ _ _ _ _ q90 (@Cash.Proof.azl (Obj.El q2) q7 q91)
   have q93 := Cash.Proof.both _ _ _ _ _ _ _ q92 q89 (@Cash.Proof.azr (Obj.El q2) q7 q91)
   have q94 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q85 q8 q86 q88 (@Cash.Proof.ajs (Obj.El q2) q7 q83 q26) q93
   have q97 := Cash.Proof.preB H _ _ _ 312 312 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
   let q100 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 312 Cash.Proof.eps)
   have q101 := Cash.Proof.preB H _ _ _ 156 156 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q101 rfl
   let q104 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 156 Cash.Proof.eps)
   have q105 := Cash.Proof.preB H _ _ _ 78 78 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 rfl
   have q109 := Cash.Proof.preB H _ _ _ 38 1 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q109 rfl
   let q112 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 38 Cash.Proof.eps)
   have q113 := Cash.Proof.preB H _ _ _ 19 19 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 rfl
   let q116 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 19 Cash.Proof.eps)
   have q117 := Cash.Proof.preB H _ _ _ 18 1 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q117 rfl
   let q120 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 18 Cash.Proof.eps)
   have q121 := Cash.Proof.preB H _ _ _ 9 9 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q121 rfl
   let q124 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 9 Cash.Proof.eps)
   have q125 := Cash.Proof.preB H _ _ _ 8 1 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q125 rfl
   let q128 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 8 Cash.Proof.eps)
   have q129 := Cash.Proof.preB H _ _ _ 4 4 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q129 rfl
   let q132 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 4 Cash.Proof.eps)
   have q133 := Cash.Proof.preB H _ _ _ 2 2 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q133 rfl
   have q136 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q7) (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   have q137 := @Cash.Proof.azr (Obj.El q2) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 1 Cash.Proof.eps))
   have q138 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 H) q136 q137
   have q139 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q138 (@And.left _ _ logH)
   have q141 := fun (q135 : Cash.L.D q9 6) => Cash.L.Product.conflict _ _ _ q12 1 1 _ (Cash.L.packD _ _ q139) (Cash.L.packD _ _ q139) q135 rfl
   have q143 := fun (q131 : Cash.L.D q132 6) => Cash.L.Product.conflict _ _ _ q134 _ _ _ (Cash.L.refute _ _ q141) (Cash.L.refute _ _ q141) q131 rfl
   have q145 := fun (q127 : Cash.L.D q128 6) => Cash.L.Product.conflict _ _ _ q130 _ _ _ (Cash.L.refute _ _ q143) (Cash.L.refute _ _ q143) q127 rfl
   have q147 := fun (q123 : Cash.L.D q124 6) => Cash.L.Product.conflict _ _ _ q126 _ 1 _ (Cash.L.refute _ _ q145) (Cash.L.packD _ _ q139) q123 rfl
   have q149 := fun (q119 : Cash.L.D q120 6) => Cash.L.Product.conflict _ _ _ q122 _ _ _ (Cash.L.refute _ _ q147) (Cash.L.refute _ _ q147) q119 rfl
   have q151 := fun (q115 : Cash.L.D q116 6) => Cash.L.Product.conflict _ _ _ q118 _ 1 _ (Cash.L.refute _ _ q149) (Cash.L.packD _ _ q139) q115 rfl
   have q153 := fun (q111 : Cash.L.D q112 6) => Cash.L.Product.conflict _ _ _ q114 _ _ _ (Cash.L.refute _ _ q151) (Cash.L.refute _ _ q151) q111 rfl
   have q155 := fun (q108 : Cash.L.D q51 6) => Cash.L.Product.conflict _ _ _ q110 _ 1 _ (Cash.L.refute _ _ q153) (Cash.L.packD _ _ q139) q108 rfl
   have q157 := fun (q107 : Cash.L.D q53 6) => Cash.L.Product.conflict _ _ _ q56 _ _ _ (Cash.L.refute _ _ q155) (Cash.L.refute _ _ q155) q107 rfl
   have q159 := fun (q103 : Cash.L.D q104 6) => Cash.L.Product.conflict _ _ _ q106 _ _ _ (Cash.L.refute _ _ q157) (Cash.L.refute _ _ q157) q103 rfl
   have q161 := fun (q99 : Cash.L.D q100 6) => Cash.L.Product.conflict _ _ _ q102 _ _ _ (Cash.L.refute _ _ q159) (Cash.L.refute _ _ q159) q99 rfl
   have q163 := fun (q96 : Cash.L.D q81 6) => Cash.L.Product.conflict _ _ _ q98 _ _ _ (Cash.L.refute _ _ q161) (Cash.L.refute _ _ q161) q96 rfl
   have q165 := fun (q95 : Cash.L.D q79 6) => Cash.L.Product.conflict _ _ _ q88 _ 1 _ (Cash.L.refute _ _ q163) (Cash.L.packD _ _ q139) q95 rfl
   have q166 := @Cash.L.weaken (Obj.El q2) _ q79 1 3 rfl (Cash.L.refute _ _ q165)
   have q167 := @Cash.Proof.cLeaf (Obj.El q2) q7 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q168 := @Cash.Proof.cLeaf (Obj.El q2) q7 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q169 := @Cash.Proof.cLeaf (Obj.El q2) q7 q80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q170 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
   have q171 := @Cash.Proof.both (Obj.El q2) _ q26 (Cash.Proof.leaf ⟨0, 1, 0⟩ q80) q170 q91 Cash.Proof.z Cash.Proof.z Cash.Proof.z q168 q169 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   have q172 := Cash.Proof.both _ _ _ _ _ _ _ q171 q167 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   have q174 := fun (q78 : Cash.L.D q84 3) => Cash.L.orClash _ _ _ _ q94 q166 (Cash.L.negD _ _ _ q172 q78)
   have q175 := @Cash.L.unpackD (Obj.El q2) q7 q84 Cash.Proof.Kind.eq (Cash.L.refute _ _ q174)
   have q176 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 511⟩) (⟨1, 0, 511⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q82) (@Eq.refl Bool true)
   have q177 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 511⟩) (⟨1, 0, 511⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q13) rfl
   have q178 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 511⟩) (⟨0, 1, 511⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q80) (@Eq.refl Bool true)
   let q179 := Cash.Proof.leaf ⟨0, 1, 511⟩ q80
   have q180 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.leaf ⟨1, 0, 511⟩ q13) q179
   let q181 := Cash.Proof.leaf ⟨1, 0, 511⟩ q82
   have q182 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 511⟩ q13) q179) q181
   have q183 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q177 q178 q180) q176 q182
   have q184 := @Cash.L.linkAtom (Obj.El q2) q7 Cash.L.HRules.hyperLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 1250 Cash.Proof.eps))
   have q185 := @Cash.L.linkAtom (Obj.El q2) q7 Cash.L.HRules.hyperLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 2500 Cash.Proof.eps))
   have q186 := Cash.Proof.preB H _ _ _ 1250 1250 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q187 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q186 rfl
   let q188 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 1250 Cash.Proof.eps))) 1 Cash.Proof.eps
   have q189 := @Cash.Proof.aLeaf (Obj.El q2) q7 q188 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q190 := @Cash.Proof.cLeaf (Obj.El q2) q7 q188 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q191 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 2500 Cash.Proof.eps))) 1 Cash.Proof.eps
   let q192 := Cash.Proof.leaf ⟨1, 0, 0⟩ q191
   have q193 := Cash.Proof.left0 _ _ _ _ _ q190 (@Cash.Proof.azl (Obj.El q2) q7 q192)
   have q194 := Cash.L.sqLinked _ _ _ _ _ _ q184 q185 q187 q189 q193
   have q195 := @Cash.Proof.cLeaf (Obj.El q2) q7 q191 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q196 := Cash.Proof.both _ _ _ _ _ _ _ q190 q195 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   have q197 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q188) (@Eq.refl Bool true)
   have q198 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q191) rfl
   let q199 := Cash.Proof.leaf ⟨1, 0, 0⟩ q188
   let q200 := Cash.Proof.leaf ⟨0, 1, 1⟩ q191
   have q201 := Cash.Proof.mulL _ _ _ _ _ _ q197 q198 (@Cash.Proof.aj (Obj.El q2) q7 q199 q200)
   have q202 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos (Obj.El q2) q7 (⟨1, 0, 1⟩) rfl) q201 (Cash.L.negD _ _ 4 q196 (Cash.L.packD _ _ q194))
   have q203 := @Cash.L.unpackD (Obj.El q2) q7 (Cash.Proof.node q199 q200) Cash.Proof.Kind.eq q202
   have q204 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1023⟩) (⟨1, 0, 1023⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q188) rfl
   have q205 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 1023⟩) (⟨0, 1, 2047⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q191) rfl
   let q206 := Cash.Proof.leaf ⟨0, 1, 2047⟩ q191
   have q207 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.leaf ⟨1, 0, 1023⟩ q188) q206
   have q208 := Cash.Proof.heqMul _ _ _ q203 (Cash.Proof.mulL _ _ _ _ _ _ q204 q205 q207)
   have q209 := Cash.Proof.preB H _ _ _ 625 625 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q209 rfl
   have q211 := @Cash.Proof.aLeaf (Obj.El q2) q7 q80 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q212 := @Cash.Proof.cLeaf (Obj.El q2) q7 q80 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q213 := @Cash.Proof.left1 (Obj.El q2) _ q199 (Cash.Proof.leaf ⟨0, 2, 0⟩ q80) (Cash.Proof.leaf ⟨2, 0, 0⟩ q80) Cash.Proof.z q199 q212 (@Cash.Proof.azr (Obj.El q2) q7 q199)
   have q214 := Cash.L.sqLinked _ _ _ _ _ _ q86 q184 q210 q211 q213
   have q215 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1023⟩) (⟨0, 1, 1023⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q188) rfl
   have q216 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1023⟩) (⟨1, 0, 511⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q80) rfl
   have q217 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.leaf ⟨0, 1, 1023⟩ q188) (Cash.Proof.leaf ⟨1, 0, 511⟩ q80)
   have q218 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q214)) (Cash.Proof.mulL _ _ _ _ _ _ q215 q216 q217)
   have q219 := Cash.Proof.hadd _ _ _ _ _ q208 q218 (@Cash.Proof.left0 _ _ _ q206 _ _ _ (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ q188 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.aj _ _ _ q206))
   have q220 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q175 q183) q219 (@Cash.Proof.both _ _ _ q181 _ q206 _ _ _ (@Cash.Proof.left1 _ _ _ q179 _ _ _ (@Cash.Proof.cLeaf _ _ q80 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azr _ _ _)) (@Cash.Proof.ajs _ _ q181 q206) (@Cash.Proof.aj _ _ _ _))
   have q221 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q72 q77) q220 (@Cash.Proof.both _ _ q75 q76 _ _ _ _ _ (@Cash.Proof.aj _ _ q75 _) (@Cash.Proof.right1 _ _ q206 q181 q76 _ _ (@Cash.Proof.aj _ _ q76 q181)
     (@Cash.Proof.aj _ _ q206 _)) (@Cash.Proof.aj _ _ _ _))
   have q222 := @Cash.Proof.aLeaf (Obj.El q2) q7 q13 (⟨0, 625, 511⟩) (⟨1, 0, 511⟩) (⟨0, 39, 31⟩) rfl
   have q223 := @Cash.Proof.aj (Obj.El q2) q7 q75 (Cash.Proof.leaf ⟨0, 39, 31⟩ q13)
   let q224 := Cash.Proof.node q75 (Cash.Proof.leaf ⟨0, 39, 31⟩ q13)
   have q225 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.leaf ⟨1, 0, 8191⟩ q46) q224
   have q226 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q222 q223) q225
   have q227 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 8191⟩ q46) q224) (Cash.Proof.node q206 (Cash.Proof.node q76 q181))
   have q228 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q50 q221 (Cash.Proof.right0 _ _ _ _ _ q226 q227)
   let q230 := Cash.Proof.pre (Cash.L.Lg q128) 1 Cash.Proof.eps
   let q231 := Cash.Proof.leaf ⟨1, 0, 0⟩ q230
   let q232 := Cash.Proof.pre (Cash.L.Lg q124) 1 Cash.Proof.eps
   let q233 := Cash.Proof.node (Cash.Proof.node q26 q231) (Cash.Proof.leaf ⟨0, 1, 0⟩ q232)
   have q234 := @Cash.L.linkAtom (Obj.El q2) q7 Cash.L.HRules.hyperLaw q128
   have q235 := @Cash.L.linkAtom (Obj.El q2) q7 Cash.L.HRules.hyperLaw q124
   have q236 := @Cash.Proof.cLeaf (Obj.El q2) q7 q230 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q237 := @Cash.Proof.both (Obj.El q2) _ q170 (Cash.Proof.leaf ⟨0, 1, 0⟩ q230) q26 q231 Cash.Proof.z Cash.Proof.z Cash.Proof.z q90 q236 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   have q238 := @Cash.Proof.azl (Obj.El q2) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q232)
   have q239 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q234 q8 q235 q126 (@Cash.Proof.ajs (Obj.El q2) q7 q231 q26) (Cash.Proof.left0 _ _ _ _ _ q237 q238)
   have q240 := @Cash.L.weaken (Obj.El q2) _ q124 1 3 rfl (Cash.L.refute _ _ q147)
   have q241 := @Cash.Proof.cLeaf (Obj.El q2) q7 q232 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q242 := @Cash.Proof.cLeaf (Obj.El q2) q7 q230 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q243 := @Cash.Proof.both (Obj.El q2) _ q26 q231 q170 (Cash.Proof.leaf ⟨0, 1, 0⟩ q230) Cash.Proof.z Cash.Proof.z Cash.Proof.z q168 q242 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   have q244 := Cash.Proof.both _ _ _ _ _ _ _ q243 q241 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   have q246 := fun (q229 : Cash.L.D q233 3) => Cash.L.orClash _ _ _ _ q239 q240 (Cash.L.negD _ _ _ q244 q229)
   have q247 := @Cash.L.unpackD (Obj.El q2) q7 q233 Cash.Proof.Kind.eq (Cash.L.refute _ _ q246)
   have q248 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q232) (@Eq.refl Bool true)
   have q249 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q13) rfl
   have q250 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q230) (@Eq.refl Bool true)
   let q251 := Cash.Proof.leaf ⟨1, 0, 7⟩ q230
   have q252 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.leaf ⟨1, 0, 7⟩ q13) q251
   let q253 := Cash.Proof.leaf ⟨0, 1, 7⟩ q232
   have q254 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 7⟩ q13) q251) q253
   have q255 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q249 q250 q252) q248 q254
   have q256 := @Cash.L.linkAtom (Obj.El q2) q7 Cash.L.HRules.hyperLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 5000 Cash.Proof.eps))
   have q257 := Cash.Proof.preB H _ _ _ 2500 2500 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q258 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q257 rfl
   have q259 := @Cash.Proof.aLeaf (Obj.El q2) q7 q191 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q260 := @Cash.Proof.cLeaf (Obj.El q2) q7 q191 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q261 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 5000 Cash.Proof.eps))) 1 Cash.Proof.eps
   let q262 := Cash.Proof.leaf ⟨1, 0, 0⟩ q261
   have q263 := Cash.Proof.left0 _ _ _ _ _ q260 (@Cash.Proof.azl (Obj.El q2) q7 q262)
   have q264 := Cash.L.sqLinked _ _ _ _ _ _ q185 q256 q258 q259 q263
   have q265 := @Cash.Proof.cLeaf (Obj.El q2) q7 q261 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q266 := Cash.Proof.both _ _ _ _ _ _ _ q260 q265 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   have q267 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q191) rfl
   have q268 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q261) rfl
   have q269 := Cash.Proof.mulL _ _ _ _ _ _ q267 q268 (@Cash.Proof.aj _ _ q192 _)
   have q270 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos (Obj.El q2) q7 (⟨1, 0, 1⟩) rfl) q269 (Cash.L.negD _ _ 4 q266 (Cash.L.packD _ _ q264))
   have q271 := @Cash.L.unpackD (Obj.El q2) q7 (Cash.Proof.node q192 (Cash.Proof.leaf ⟨0, 1, 1⟩ q261)) Cash.Proof.Kind.eq q270
   have q272 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2047⟩) (⟨1, 0, 2047⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q191) rfl
   have q273 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 2047⟩) (⟨0, 1, 4095⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q261) rfl
   have q274 := Cash.Proof.mulL _ _ _ _ _ _ q272 q273 (@Cash.Proof.aj _ _ _ _)
   have q275 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q247 q255) (Cash.Proof.heqMul _ _ _ q271 q274) (@Cash.Proof.both _ _ _ q253 _ _ _ _ _ (@Cash.Proof.left1 _ _ _ q251 _ _ _ (@Cash.Proof.aj _ _ q251 _)
     (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ q253 _) (@Cash.Proof.aj _ _ _ _))
   have q276 := @Cash.L.linkAtom (Obj.El q2) q7 Cash.L.HRules.hyperLaw q104
   have q277 := @Cash.Proof.aLeaf (Obj.El q2) q7 q60 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q278 := @Cash.Proof.cLeaf (Obj.El q2) q7 q60 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q279 := Cash.Proof.pre (Cash.L.Lg q104) 1 Cash.Proof.eps
   let q280 := Cash.Proof.leaf ⟨1, 0, 0⟩ q279
   have q281 := Cash.Proof.left0 _ _ _ _ _ q278 (@Cash.Proof.azl (Obj.El q2) q7 q280)
   have q282 := Cash.L.sqLinked _ _ _ _ _ _ q54 q276 q106 q277 q281
   have q283 := @Cash.Proof.cLeaf (Obj.El q2) q7 q279 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q284 := Cash.Proof.both _ _ _ _ _ _ _ q278 q283 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   have q285 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q60) rfl
   have q286 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q279) rfl
   have q287 := Cash.Proof.mulL _ _ _ _ _ _ q285 q286 (@Cash.Proof.aj _ _ q61 _)
   have q288 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos (Obj.El q2) q7 (⟨1, 0, 1⟩) rfl) q287 (Cash.L.negD _ _ 4 q284 (Cash.L.packD _ _ q282))
   have q289 := @Cash.L.unpackD (Obj.El q2) q7 (Cash.Proof.node q61 (Cash.Proof.leaf ⟨0, 1, 1⟩ q279)) Cash.Proof.Kind.eq q288
   have q290 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 63⟩) (⟨1, 0, 63⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q60) rfl
   have q291 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 63⟩) (⟨0, 1, 127⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q279) rfl
   have q292 := Cash.Proof.mulL _ _ _ _ _ _ q290 q291 (@Cash.Proof.aj _ _ _ _)
   let q293 := Cash.Proof.pre (hlog q5) 1 Cash.Proof.eps
   have q294 := @Cash.Proof.cLeaf (Obj.El q2) q7 q293 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q295 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 (hlog q5)) q294
   let q296 := Cash.Proof.leaf ⟨0, 1, 0⟩ q293
   have q297 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q46) q296
   have q298 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q38 q40) q295 q297
   have q299 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q298 (And.right (Cash.L.HRules.exp q4))
   have q300 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 8191⟩) (⟨0, 1, 8191⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q46) rfl
   have q301 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 8191⟩) (⟨1, 0, 8191⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q293) (@Eq.refl Bool true)
   let q302 := Cash.Proof.leaf ⟨0, 1, 8191⟩ q46
   let q303 := Cash.Proof.leaf ⟨1, 0, 8191⟩ q293
   have q304 := Cash.Proof.mulL _ _ _ _ _ _ q300 q301 (@Cash.Proof.aj (Obj.El q2) q7 q302 q303)
   have q305 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q299)) q304
   let q307 := Cash.Proof.pre (Cash.L.Lg q112) 1 Cash.Proof.eps
   let q308 := Cash.Proof.node (Cash.Proof.node q68 q170) (Cash.Proof.leaf ⟨0, 1, 0⟩ q307)
   have q309 := @Cash.L.linkAtom (Obj.El q2) q7 Cash.L.HRules.hyperLaw q112
   let q310 := Cash.Proof.leaf ⟨1, 0, 0⟩ q307
   have q311 := Cash.Proof.left1 _ _ _ _ _ q90 (@Cash.Proof.azr (Obj.El q2) q7 q68)
   have q312 := @Cash.Proof.cLeaf (Obj.El q2) q7 q307 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q313 := @Cash.Proof.both (Obj.El q2) _ (Cash.Proof.node q68 q170) (Cash.Proof.leaf ⟨0, 1, 0⟩ q307) q26 q310 q68 Cash.Proof.z q68 q311 q312 (@Cash.Proof.azr (Obj.El q2) q7 q68)
   have q314 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q309 q8 q52 q110 (@Cash.Proof.ajs (Obj.El q2) q7 q310 q26) q313
   have q315 := @Cash.L.weaken (Obj.El q2) _ q51 1 3 rfl (Cash.L.refute _ _ q155)
   have q316 := fun (q306 : Cash.L.D q308 3) => Cash.L.orClash _ _ _ _ q314 q315 q306
   have q317 := @Cash.L.unpackD (Obj.El q2) q7 q308 Cash.Proof.Kind.eq (Cash.L.refute _ _ q316)
   have q318 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q307) (@Eq.refl Bool true)
   have q319 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q57) rfl
   have q320 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q13) rfl
   let q321 := Cash.Proof.leaf ⟨0, 1, 31⟩ q57
   have q322 := @Cash.Proof.aj (Obj.El q2) q7 q321 (Cash.Proof.leaf ⟨1, 0, 31⟩ q13)
   let q323 := Cash.Proof.leaf ⟨1, 0, 31⟩ q307
   have q324 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q321 (Cash.Proof.leaf ⟨1, 0, 31⟩ q13)) q323
   have q325 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q319 q320 q322) q318 q324
   have q326 := Cash.Proof.hadd _ _ _ _ _ q305 (Cash.Proof.heqMul _ _ _ q317 q325) (@Cash.Proof.left0 _ _ q302 q303 _ _ _ (@Cash.Proof.right0 _ _ _ q323 q302 _ _ (@Cash.Proof.aj _ _ q302 _) (@Cash.Proof.aj _ _ _ q323))
     (@Cash.Proof.aj _ _ _ q303))
   let q328 := Cash.Proof.pre (Cash.L.Lg q120) 1 Cash.Proof.eps
   let q329 := Cash.Proof.leaf ⟨1, 0, 0⟩ q328
   let q330 := Cash.Proof.pre (Cash.L.Lg q116) 1 Cash.Proof.eps
   let q331 := Cash.Proof.node (Cash.Proof.node q26 q329) (Cash.Proof.leaf ⟨0, 1, 0⟩ q330)
   have q332 := @Cash.L.linkAtom (Obj.El q2) q7 Cash.L.HRules.hyperLaw q120
   have q333 := @Cash.L.linkAtom (Obj.El q2) q7 Cash.L.HRules.hyperLaw q116
   have q334 := @Cash.Proof.cLeaf (Obj.El q2) q7 q328 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q335 := @Cash.Proof.both (Obj.El q2) _ q170 (Cash.Proof.leaf ⟨0, 1, 0⟩ q328) q26 q329 Cash.Proof.z Cash.Proof.z Cash.Proof.z q90 q334 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   have q336 := @Cash.Proof.azl (Obj.El q2) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q330)
   have q337 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q332 q8 q333 q118 (@Cash.Proof.ajs (Obj.El q2) q7 q329 q26) (Cash.Proof.left0 _ _ _ _ _ q335 q336)
   have q338 := @Cash.L.weaken (Obj.El q2) _ q116 1 3 rfl (Cash.L.refute _ _ q151)
   have q339 := @Cash.Proof.cLeaf (Obj.El q2) q7 q330 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q340 := @Cash.Proof.cLeaf (Obj.El q2) q7 q328 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q341 := @Cash.Proof.both (Obj.El q2) _ q26 q329 q170 (Cash.Proof.leaf ⟨0, 1, 0⟩ q328) Cash.Proof.z Cash.Proof.z Cash.Proof.z q168 q340 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   have q342 := Cash.Proof.both _ _ _ _ _ _ _ q341 q339 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   have q344 := fun (q327 : Cash.L.D q331 3) => Cash.L.orClash _ _ _ _ q337 q338 (Cash.L.negD _ _ _ q342 q327)
   have q345 := @Cash.L.unpackD (Obj.El q2) q7 q331 Cash.Proof.Kind.eq (Cash.L.refute _ _ q344)
   have q346 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 15⟩) (⟨0, 1, 15⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q330) (@Eq.refl Bool true)
   have q347 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 15⟩) (⟨1, 0, 15⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q13) rfl
   have q348 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 15⟩) (⟨1, 0, 15⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q328) (@Eq.refl Bool true)
   let q349 := Cash.Proof.leaf ⟨1, 0, 15⟩ q328
   have q350 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.leaf ⟨1, 0, 15⟩ q13) q349
   let q351 := Cash.Proof.leaf ⟨0, 1, 15⟩ q330
   have q352 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 15⟩ q13) q349) q351
   have q353 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q347 q348 q350) q346 q352
   have q354 := @Cash.Proof.aLeaf (Obj.El q2) q7 q13 (⟨1, 0, 31⟩) (⟨1, 0, 15⟩) (⟨3, 0, 31⟩) rfl
   have q355 := @Cash.Proof.aj (Obj.El q2) q7 q321 (Cash.Proof.leaf ⟨3, 0, 31⟩ q13)
   let q356 := Cash.Proof.node q321 (Cash.Proof.leaf ⟨3, 0, 31⟩ q13)
   have q357 := @Cash.Proof.left1 (Obj.El q2) _ q321 (Cash.Proof.leaf ⟨1, 0, 31⟩ q13) (Cash.Proof.leaf ⟨1, 0, 15⟩ q13) (Cash.Proof.leaf ⟨3, 0, 31⟩ q13) q356 q354 q355
   have q358 := Cash.Proof.left1 _ _ _ _ _ q357 (@Cash.Proof.aj (Obj.El q2) q7 q302 q356)
   let q359 := Cash.Proof.node q302 q356
   let q360 := Cash.Proof.node q323 q349
   have q361 := Cash.Proof.both _ _ _ _ _ _ _ q358 (@Cash.Proof.aj (Obj.El q2) q7 q323 q349) (@Cash.Proof.aj (Obj.El q2) q7 q359 q360)
   let q362 := Cash.Proof.node q303 q351
   have q363 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q359 q360) q362
   have q364 := Cash.Proof.both _ _ _ _ _ _ _ q361 (@Cash.Proof.aj (Obj.El q2) q7 q303 q351) q363
   have q365 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q326 (Cash.Proof.heqMul _ _ _ q345 q353) q364
   have q366 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q289 q292) q365 (@Cash.Proof.both _ _ _ _ _ q362 _ _ _ (@Cash.Proof.right1 _ _ q359 q360 _ _ _ (@Cash.Proof.aj _ _ _ q360) (@Cash.Proof.aj _ _ q359 _))
     (@Cash.Proof.aj _ _ _ q362) (@Cash.Proof.aj _ _ _ _))
   have q367 := @Cash.Proof.aLeaf (Obj.El q2) q7 q13 (⟨1, 0, 7⟩) (⟨3, 0, 31⟩) (⟨7, 0, 31⟩) rfl
   have q368 := @Cash.Proof.aj (Obj.El q2) q7 q321 (Cash.Proof.leaf ⟨7, 0, 31⟩ q13)
   let q369 := Cash.Proof.node q321 (Cash.Proof.leaf ⟨7, 0, 31⟩ q13)
   have q370 := @Cash.Proof.right1 (Obj.El q2) _ q321 (Cash.Proof.leaf ⟨3, 0, 31⟩ q13) (Cash.Proof.leaf ⟨1, 0, 7⟩ q13) (Cash.Proof.leaf ⟨7, 0, 31⟩ q13) q369 q367 q368
   have q371 := Cash.Proof.right1 _ _ _ _ _ q370 (@Cash.Proof.aj (Obj.El q2) q7 q302 q369)
   let q372 := Cash.Proof.node q251 (Cash.Proof.leaf ⟨1, 0, 2047⟩ q191)
   let q373 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 63⟩ q60) q360
   let q374 := Cash.Proof.node q302 q369
   let q375 := Cash.Proof.node q372 q373
   have q376 := Cash.Proof.both _ _ _ _ _ _ _ q371 (@Cash.Proof.aj (Obj.El q2) q7 q372 q373) (@Cash.Proof.aj (Obj.El q2) q7 q374 q375)
   let q377 := Cash.Proof.node q253 (Cash.Proof.leaf ⟨0, 1, 4095⟩ q261)
   let q378 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 127⟩ q279) q362
   let q379 := Cash.Proof.node q377 q378
   have q380 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q374 q375) q379
   have q381 := Cash.Proof.both _ _ _ _ _ _ _ q376 (@Cash.Proof.aj (Obj.El q2) q7 q377 q378) q380
   have q382 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q275 q366 q381
   have q383 := @Cash.Proof.cLeaf (Obj.El q2) q7 q191 (⟨0, 1, 2047⟩) (⟨1, 0, 2047⟩) rfl
   have q384 := @Cash.Proof.right1 (Obj.El q2) _ q251 (Cash.Proof.leaf ⟨1, 0, 2047⟩ q191) q206 Cash.Proof.z q251 q383 (@Cash.Proof.azr (Obj.El q2) q7 q251)
   have q385 := @Cash.Proof.cLeaf (Obj.El q2) q7 q60 (⟨0, 1, 63⟩) (⟨1, 0, 63⟩) rfl
   let q386 := Cash.Proof.node q181 q323
   have q387 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q7 q181 q323) (@Cash.Proof.aj (Obj.El q2) q7 q386 q349)
   let q388 := Cash.Proof.node q386 q349
   have q389 := Cash.Proof.both _ _ _ _ _ _ _ q385 q387 (@Cash.Proof.azl (Obj.El q2) q7 q388)
   have q390 := Cash.Proof.both _ _ _ _ _ _ _ q384 q389 (@Cash.Proof.aj (Obj.El q2) q7 q251 q388)
   have q391 := @Cash.Proof.cLeaf (Obj.El q2) q7 q46 (⟨1, 0, 8191⟩) (⟨0, 1, 8191⟩) rfl
   have q392 := @Cash.Proof.cLeaf (Obj.El q2) q7 q57 (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) rfl
   have q393 := @Cash.Proof.aLeaf (Obj.El q2) q7 q13 (⟨0, 39, 31⟩) (⟨7, 0, 31⟩) (⟨0, 1, 0⟩) rfl
   have q394 := @Cash.Proof.both (Obj.El q2) _ q75 (Cash.Proof.leaf ⟨0, 39, 31⟩ q13) q321 (Cash.Proof.leaf ⟨7, 0, 31⟩ q13) Cash.Proof.z q170 q170 q392 q393 (@Cash.Proof.azl (Obj.El q2) q7 q170)
   have q395 := Cash.Proof.both _ _ _ _ _ _ _ q391 q394 (@Cash.Proof.azl (Obj.El q2) q7 q170)
   let q396 := Cash.Proof.node q251 q388
   have q397 := Cash.Proof.both _ _ _ _ _ _ _ q395 q390 (@Cash.Proof.aj (Obj.El q2) q7 q170 q396)
   have q398 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q170 q396) q379
   have q399 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q228 q382 (Cash.Proof.right0 _ _ _ _ _ q397 q398)
   have q400 := @Cash.Proof.aLeaf (Obj.El q2) q7 q232 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q401 := @Cash.Proof.cLeaf (Obj.El q2) q7 q232 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q402 := @Cash.Proof.left1 (Obj.El q2) _ q329 (Cash.Proof.leaf ⟨0, 2, 0⟩ q232) (Cash.Proof.leaf ⟨2, 0, 0⟩ q232) Cash.Proof.z q329 q401 (@Cash.Proof.azr (Obj.El q2) q7 q329)
   have q403 := Cash.L.sqLinked _ _ _ _ _ _ q235 q332 q122 q400 q402
   have q404 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 15⟩) (⟨0, 1, 15⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q328) rfl
   have q405 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 15⟩) (⟨1, 0, 7⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q232) rfl
   let q406 := Cash.Proof.leaf ⟨0, 1, 15⟩ q328
   let q407 := Cash.Proof.leaf ⟨1, 0, 7⟩ q232
   have q408 := Cash.Proof.mulL _ _ _ _ _ _ q404 q405 (@Cash.Proof.aj (Obj.El q2) q7 q406 q407)
   have q409 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q403)) q408
   let q410 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre H 10000 Cash.Proof.eps)
   have q411 := @Cash.L.linkAtom (Obj.El q2) q7 Cash.L.HRules.hyperLaw q410
   have q412 := Cash.Proof.preB H _ _ _ 5000 5000 (@Cash.Proof.epsL (Obj.El q2) q7 Cash.Proof.eps)
   have q413 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q412 rfl
   have q414 := @Cash.Proof.aLeaf (Obj.El q2) q7 q261 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q415 := @Cash.Proof.cLeaf (Obj.El q2) q7 q261 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q416 := Cash.Proof.pre (Cash.L.Lg q410) 1 Cash.Proof.eps
   let q417 := Cash.Proof.leaf ⟨1, 0, 0⟩ q416
   have q418 := Cash.Proof.left0 _ _ _ _ _ q415 (@Cash.Proof.azl (Obj.El q2) q7 q417)
   have q419 := Cash.L.sqLinked _ _ _ _ _ _ q256 q411 q413 q414 q418
   have q420 := @Cash.Proof.cLeaf (Obj.El q2) q7 q416 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q421 := Cash.Proof.both _ _ _ _ _ _ _ q415 q420 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   have q422 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q261) rfl
   have q423 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q416) rfl
   have q424 := Cash.Proof.mulL _ _ _ _ _ _ q422 q423 (@Cash.Proof.aj _ _ q262 _)
   have q425 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos (Obj.El q2) q7 (⟨1, 0, 1⟩) rfl) q424 (Cash.L.negD _ _ 4 q421 (Cash.L.packD _ _ q419))
   have q426 := @Cash.L.unpackD (Obj.El q2) q7 (Cash.Proof.node q262 (Cash.Proof.leaf ⟨0, 1, 1⟩ q416)) Cash.Proof.Kind.eq q425
   have q427 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4095⟩) (⟨1, 0, 4095⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q261) rfl
   have q428 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 4095⟩) (⟨0, 1, 8191⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q416) rfl
   have q429 := Cash.Proof.mulL _ _ _ _ _ _ q427 q428 (@Cash.Proof.aj _ _ _ _)
   have q430 := Cash.Proof.hadd _ _ _ _ _ q409 (Cash.Proof.heqMul _ _ _ q426 q429) (@Cash.Proof.left1 _ _ q406 q407 _ _ _ (@Cash.Proof.right0 _ _ _ _ q407 _ _ (@Cash.Proof.aj _ _ q407 _) (@Cash.Proof.aj _ _ _ _))
     (@Cash.Proof.aj _ _ q406 _))
   let q432 := Cash.Proof.node q417 q296
   have q433 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ q5 _ _ _ _ (@Cash.Proof.normAtom _ _ q5) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q7) (@Cash.Proof.azl
     (Obj.El q2) q7 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) (And.left (Cash.L.HRules.exp q4))
   have q434 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 H)
   have q435 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q434 q12) q134
   have q436 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q435 q130) (@Cash.Proof.normAtom (Obj.El q2) q7 H) q126
   have q437 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q436 q122) (@Cash.Proof.normAtom (Obj.El q2) q7 H) q118
   have q438 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q437 q114) (@Cash.Proof.normAtom (Obj.El q2) q7 H) q110
   have q439 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q438 q56) q106
   have q440 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q439 q102) q98
   have q441 := Cash.Proof.powSucc _ _ _ _ _ q440 (@Cash.Proof.normAtom (Obj.El q2) q7 H) q88
   have q442 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q441 q210) q187
   have q443 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q442 q258) q413
   let q444 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q445 := @Cash.Proof.cLeaf (Obj.El q2) q7 q444 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q446 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q5) q445
   have q447 := @Cash.Proof.aj (Obj.El q2) q7 q410 (Cash.Proof.leaf ⟨0, 1, 0⟩ q444)
   have q449 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q5) (@Cash.Proof.normAtom (Obj.El q2) q7 (hlog q5))
   have q450 := @Cash.Proof.cLeaf (Obj.El q2) q7 q444 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q451 := @Cash.Proof.left1 (Obj.El q2) _ q410 (Cash.Proof.leaf ⟨0, 1, 0⟩ q444) (Cash.Proof.leaf ⟨1, 0, 0⟩ q444) Cash.Proof.z q410 q450 (@Cash.Proof.azr (Obj.El q2) q7 q410)
   have q452 := @Cash.Proof.cLeaf (Obj.El q2) q7 q293 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q453 := @Cash.Proof.left1 (Obj.El q2) _ q417 q296 (Cash.Proof.leaf ⟨1, 0, 0⟩ q293) Cash.Proof.z q417 q452 (@Cash.Proof.azr (Obj.El q2) q7 q417)
   have q457 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 8191⟩) (⟨1, 0, 8191⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q416) rfl
   have q458 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 8191⟩) (⟨0, 1, 8191⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q293) rfl
   let q459 := Cash.Proof.leaf ⟨1, 0, 8191⟩ q416
   let q460 := Cash.Proof.leaf ⟨0, 1, 8191⟩ q293
   have q461 := Cash.Proof.mulL _ _ _ _ _ _ q457 q458 (@Cash.Proof.aj (Obj.El q2) q7 q459 q460)
   have q462 := @Cash.L.linkAtom (Obj.El q2) q7 Cash.L.HRules.hyperLaw q132
   have q463 := @Cash.Proof.aLeaf (Obj.El q2) q7 q16 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q464 := @Cash.Proof.cLeaf (Obj.El q2) q7 q16 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q465 := Cash.Proof.pre (Cash.L.Lg q132) 1 Cash.Proof.eps
   have q466 := @Cash.Proof.azl (Obj.El q2) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q465)
   have q467 := Cash.L.sqLinked _ _ _ _ _ _ q10 q462 q134 q463 (Cash.Proof.left0 _ _ _ _ _ q464 q466)
   have q468 := @Cash.Proof.cLeaf (Obj.El q2) q7 q465 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q469 := @Cash.Proof.both (Obj.El q2) _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q16) (Cash.Proof.leaf ⟨1, 0, 0⟩ q465) (Cash.Proof.leaf ⟨2, 0, 0⟩ q16) (Cash.Proof.leaf ⟨0, 1, 0⟩ q465) Cash.Proof.z Cash.Proof.z Cash.Proof.z q464 q468
     (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   have q470 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q16) rfl
   have q471 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q465) (@Eq.refl Bool true)
   let q472 := Cash.Proof.leaf ⟨0, 1, 1⟩ q465
   have q473 := Cash.Proof.mulL _ _ _ _ _ _ q470 q471 (@Cash.Proof.aj (Obj.El q2) q7 q17 q472)
   have q474 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos (Obj.El q2) q7 (⟨1, 0, 1⟩) rfl) q473 (Cash.L.negD _ _ 4 q469 (Cash.L.packD _ _ q467))
   have q475 := @Cash.L.unpackD (Obj.El q2) q7 (Cash.Proof.node q17 q472) Cash.Proof.Kind.eq q474
   have q476 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q16) rfl
   have q477 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q465) rfl
   let q478 := Cash.Proof.leaf ⟨1, 0, 1⟩ q16
   have q479 := @Cash.Proof.aj (Obj.El q2) q7 q478 (Cash.Proof.leaf ⟨0, 1, 3⟩ q465)
   have q480 := Cash.Proof.heqMul _ _ _ q475 (Cash.Proof.mulL _ _ _ _ _ _ q476 q477 q479)
   have q482 := @Cash.Proof.aLeaf (Obj.El q2) q7 q465 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q483 := @Cash.Proof.cLeaf (Obj.El q2) q7 q465 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q484 := @Cash.Proof.left1 (Obj.El q2) _ q231 (Cash.Proof.leaf ⟨0, 2, 0⟩ q465) (Cash.Proof.leaf ⟨2, 0, 0⟩ q465) Cash.Proof.z q231 q483 (@Cash.Proof.azr (Obj.El q2) q7 q231)
   have q485 := Cash.L.sqLinked _ _ _ _ _ _ q462 q234 q130 q482 q484
   have q486 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7⟩) (⟨0, 1, 7⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q230) rfl
   have q487 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 7⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q465) rfl
   let q488 := Cash.Proof.leaf ⟨0, 1, 7⟩ q230
   have q489 := @Cash.Proof.aj (Obj.El q2) q7 q488 (Cash.Proof.leaf ⟨1, 0, 3⟩ q465)
   have q490 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q485)) (Cash.Proof.mulL _ _ _ _ _ _ q486 q487 q489)
   have q491 := @Cash.Proof.cLeaf (Obj.El q2) q7 q465 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
   let q492 := Cash.Proof.node q459 q478
   have q493 := Cash.Proof.left1 _ _ _ _ _ q491 (@Cash.Proof.azr (Obj.El q2) q7 q492)
   have q494 := Cash.Proof.left0 _ _ _ _ _ q493 (@Cash.Proof.aj (Obj.El q2) q7 q492 q460)
   have q495 := @Cash.Proof.aj (Obj.El q2) q7 q488 (Cash.Proof.node q492 q460)
   have q497 := @Cash.Proof.cLeaf (Obj.El q2) q7 q416 (⟨0, 1, 8191⟩) (⟨1, 0, 8191⟩) rfl
   have q498 := @Cash.Proof.right0 (Obj.El q2) _ q459 q478 (Cash.Proof.leaf ⟨0, 1, 8191⟩ q416) Cash.Proof.z q478 q497 (@Cash.Proof.azl (Obj.El q2) q7 q478)
   let q499 := Cash.Proof.node q407 (Cash.Proof.leaf ⟨1, 0, 4095⟩ q261)
   have q500 := Cash.Proof.left1 _ _ _ _ _ q498 (@Cash.Proof.aj (Obj.El q2) q7 q499 q478)
   let q501 := Cash.Proof.node q499 q478
   have q502 := Cash.Proof.right0 _ _ _ _ _ q500 (@Cash.Proof.aj (Obj.El q2) q7 q501 q460)
   have q503 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q488 q406) (Cash.Proof.node q501 q460)
   have q504 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Obj.El q2) q7 q406 q488) q502 q503
   have q506 := @Cash.L.linkAtom (Obj.El q2) q7 Cash.L.HRules.hyperLaw q100
   have q507 := @Cash.Proof.aLeaf (Obj.El q2) q7 q279 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q508 := @Cash.Proof.cLeaf (Obj.El q2) q7 q279 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q509 := Cash.Proof.pre (Cash.L.Lg q100) 1 Cash.Proof.eps
   have q510 := @Cash.Proof.azl (Obj.El q2) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q509)
   have q511 := Cash.L.sqLinked _ _ _ _ _ _ q276 q506 q102 q507 (Cash.Proof.left0 _ _ _ _ _ q508 q510)
   have q512 := @Cash.Proof.cLeaf (Obj.El q2) q7 q509 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q513 := @Cash.Proof.both (Obj.El q2) _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q279) (Cash.Proof.leaf ⟨1, 0, 0⟩ q509) (Cash.Proof.leaf ⟨2, 0, 0⟩ q279) (Cash.Proof.leaf ⟨0, 1, 0⟩ q509) Cash.Proof.z Cash.Proof.z Cash.Proof.z q508 q512
     (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   have q514 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q279) rfl
   have q515 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q509) (@Eq.refl Bool true)
   let q516 := Cash.Proof.leaf ⟨0, 1, 1⟩ q509
   have q517 := Cash.Proof.mulL _ _ _ _ _ _ q514 q515 (@Cash.Proof.aj (Obj.El q2) q7 q280 q516)
   have q518 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos (Obj.El q2) q7 (⟨1, 0, 1⟩) rfl) q517 (Cash.L.negD _ _ 4 q513 (Cash.L.packD _ _ q511))
   have q519 := @Cash.L.unpackD (Obj.El q2) q7 (Cash.Proof.node q280 q516) Cash.Proof.Kind.eq q518
   have q520 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 127⟩) (⟨1, 0, 127⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q279) rfl
   have q521 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 127⟩) (⟨0, 1, 255⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q509) rfl
   let q522 := Cash.Proof.leaf ⟨1, 0, 127⟩ q279
   have q523 := @Cash.Proof.aj (Obj.El q2) q7 q522 (Cash.Proof.leaf ⟨0, 1, 255⟩ q509)
   have q524 := Cash.Proof.heqMul _ _ _ q519 (Cash.Proof.mulL _ _ _ _ _ _ q520 q521 q523)
   have q525 := @Cash.Proof.aLeaf (Obj.El q2) q7 q509 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q526 := @Cash.Proof.cLeaf (Obj.El q2) q7 q509 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q527 := @Cash.Proof.left1 (Obj.El q2) _ q83 (Cash.Proof.leaf ⟨0, 2, 0⟩ q509) (Cash.Proof.leaf ⟨2, 0, 0⟩ q509) Cash.Proof.z q83 q526 (@Cash.Proof.azr (Obj.El q2) q7 q83)
   have q528 := Cash.L.sqLinked _ _ _ _ _ _ q506 q85 q98 q525 q527
   have q529 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 511⟩) (⟨0, 1, 511⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q82) rfl
   have q530 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 511⟩) (⟨1, 0, 255⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q509) rfl
   let q531 := Cash.Proof.leaf ⟨0, 1, 511⟩ q82
   have q532 := @Cash.Proof.aj (Obj.El q2) q7 q531 (Cash.Proof.leaf ⟨1, 0, 255⟩ q509)
   have q533 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q528)) (Cash.Proof.mulL _ _ _ _ _ _ q529 q530 q532)
   have q534 := Cash.Proof.hadd _ _ _ _ _ q524 q533 (@Cash.Proof.right1 _ _ q531 _ _ q522 _ (@Cash.Proof.left1 _ _ q522 _ _ _ q522 (@Cash.Proof.cLeaf _ _ q509 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr _ _ q522))
     (@Cash.Proof.aj _ _ q531 q522))
   have q535 := @Cash.Proof.aLeaf (Obj.El q2) q7 q330 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q536 := @Cash.Proof.cLeaf (Obj.El q2) q7 q330 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q537 := @Cash.Proof.left1 (Obj.El q2) _ q310 (Cash.Proof.leaf ⟨0, 2, 0⟩ q330) (Cash.Proof.leaf ⟨2, 0, 0⟩ q330) Cash.Proof.z q310 q536 (@Cash.Proof.azr (Obj.El q2) q7 q310)
   have q538 := Cash.L.sqLinked _ _ _ _ _ _ q333 q309 q114 q535 q537
   have q539 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q307) rfl
   have q540 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 31⟩) (⟨1, 0, 15⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q330) rfl
   let q541 := Cash.Proof.leaf ⟨0, 1, 31⟩ q307
   let q542 := Cash.Proof.leaf ⟨1, 0, 15⟩ q330
   have q543 := Cash.Proof.mulL _ _ _ _ _ _ q539 q540 (@Cash.Proof.aj (Obj.El q2) q7 q541 q542)
   have q544 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q538)) q543
   have q545 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q534 q544 (@Cash.Proof.both _ _ q531 q522 q541 q542 _ _ _ (@Cash.Proof.aj _ _ q531 q541) (@Cash.Proof.aj _ _ q522 q542) (@Cash.Proof.aj _ _ _ _))
   let q546 := Cash.Proof.node q531 q541
   let q547 := Cash.Proof.node q546 q406
   have q548 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs (Obj.El q2) q7 q406 q546) (@Cash.Proof.aj (Obj.El q2) q7 q488 q547)
   let q549 := Cash.Proof.node q460 q542
   have q550 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj (Obj.El q2) q7 q460 q542) (@Cash.Proof.aj (Obj.El q2) q7 q522 q549)
   let q551 := Cash.Proof.node q522 q549
   have q552 := Cash.Proof.left1 _ _ _ _ _ q550 (@Cash.Proof.aj (Obj.El q2) q7 q501 q551)
   have q553 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q488 q547) (Cash.Proof.node q501 q551)
   have q555 := @Cash.Proof.cLeaf (Obj.El q2) q7 q230 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
   have q556 := @Cash.Proof.cLeaf (Obj.El q2) q7 q82 (⟨1, 0, 511⟩) (⟨0, 1, 511⟩) rfl
   have q557 := @Cash.Proof.cLeaf (Obj.El q2) q7 q307 (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) rfl
   have q558 := @Cash.Proof.both (Obj.El q2) _ q181 q323 q531 q541 Cash.Proof.z Cash.Proof.z Cash.Proof.z q556 q557 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   have q559 := @Cash.Proof.cLeaf (Obj.El q2) q7 q328 (⟨1, 0, 15⟩) (⟨0, 1, 15⟩) rfl
   have q560 := @Cash.Proof.both (Obj.El q2) _ q386 q349 q546 q406 Cash.Proof.z Cash.Proof.z Cash.Proof.z q558 q559 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   have q561 := @Cash.Proof.both (Obj.El q2) _ q251 q388 q488 q547 Cash.Proof.z Cash.Proof.z Cash.Proof.z q555 q560 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   have q562 := Cash.Proof.left1 _ _ _ _ _ q561 (@Cash.Proof.azr (Obj.El q2) q7 q170)
   have q563 := @Cash.Proof.cLeaf (Obj.El q2) q7 q232 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
   have q564 := @Cash.Proof.cLeaf (Obj.El q2) q7 q261 (⟨0, 1, 4095⟩) (⟨1, 0, 4095⟩) rfl
   have q565 := @Cash.Proof.both (Obj.El q2) _ q253 (Cash.Proof.leaf ⟨0, 1, 4095⟩ q261) q407 (Cash.Proof.leaf ⟨1, 0, 4095⟩ q261) Cash.Proof.z Cash.Proof.z Cash.Proof.z q563 q564 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   have q566 := Cash.Proof.right0 _ _ _ _ _ q565 (@Cash.Proof.azl (Obj.El q2) q7 q478)
   have q567 := @Cash.Proof.cLeaf (Obj.El q2) q7 q279 (⟨0, 1, 127⟩) (⟨1, 0, 127⟩) rfl
   have q568 := @Cash.Proof.cLeaf (Obj.El q2) q7 q293 (⟨1, 0, 8191⟩) (⟨0, 1, 8191⟩) rfl
   have q569 := @Cash.Proof.cLeaf (Obj.El q2) q7 q330 (⟨0, 1, 15⟩) (⟨1, 0, 15⟩) rfl
   have q570 := @Cash.Proof.both (Obj.El q2) _ q303 q351 q460 q542 Cash.Proof.z Cash.Proof.z Cash.Proof.z q568 q569 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   have q571 := @Cash.Proof.both (Obj.El q2) _ (Cash.Proof.leaf ⟨0, 1, 127⟩ q279) q362 q522 q549 Cash.Proof.z Cash.Proof.z Cash.Proof.z q567 q570 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
   have q572 := Cash.Proof.both _ _ _ _ _ _ _ q566 q571 (@Cash.Proof.azr (Obj.El q2) q7 q478)
   have q573 := Cash.Proof.both _ _ _ _ _ _ _ q562 q572 (@Cash.Proof.aj (Obj.El q2) q7 q170 q478)
   have q576 := fun (q1 : (¬H ^ 10000 ≤ q5 :)) => have q448 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q443 q446 q447) (Cash.Proof.negLE _ _ _ q1) :); have q455 := (fun (q431 : Cash.L.D q432 6) =>
     Cash.L.OrderBox.conflict _ _ _ _ _ _ q411 q449 q451 q453 _ 1 1 _ (@Cash.L.topD (Obj.El q2) q7 q410) (Cash.L.packD _ _ q433) (Cash.L.packD _ _ q448) q431 (@Eq.refl Bool true) :); have q456 := (@Cash.L.unpackD
     (Obj.El q2) q7 q432 Cash.Proof.Kind.gt (Cash.L.refute _ _ q455) :); have q481 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q456 q45 q461) q480 (@Cash.Proof.left0 _ _ q459 q460 _ _ _
     (@Cash.Proof.right0 _ _ q478 _ q459 _ _ (@Cash.Proof.aj _ _ q459 q478) (@Cash.Proof.aj _ _ _ _)) (@Cash.Proof.aj _ _ _ q460)) :); have q496 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q481 q490
     (Cash.Proof.right1 _ _ _ _ _ q494 q495) :); have q505 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q430 q496 q504 :); have q554 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q505 q545
     (Cash.Proof.both _ _ _ _ _ _ _ q548 q552 q553) :); have q574 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q399 q554 q573 :); have q575 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q27 q574
     (@Cash.Proof.both _ _ q26 _ q170 q478 _ _ _ q168 (@Cash.Proof.cLeaf _ _ q16 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q575 :)
   exact Classical.byContradiction q576)

def On (I : Hy Inv.Scale) : Prop :=
  Transfer.Prog.read ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).J) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) (fixed ℕ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Inv.Scale) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale) (fixed Inv.Scale) _ I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.J) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Inv.Scale) q6 :)
       exact Transfer.doneClose _ _ q8)) = J ∧ (Transfer.Prog.read ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).l) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) (fixed ℕ) (by
                                                   (set_option backward.isDefEq.respectTransparency false in
                                                    have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Inv.Scale) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale)
                                                      (fixed Inv.Scale) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.l) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :);
                                                      (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Inv.Scale) q6 :)
                                                    exact Transfer.doneClose _ _ q8))) = l ∧ 
                            (Transfer.Prog.read ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).G) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) (fixed ℕ) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Inv.Scale) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale) (fixed Inv.Scale) _ I _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.G) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Inv.Scale) q6 :)
                                 exact Transfer.doneClose _ _ q8))) = G ∧ (Transfer.Prog.read ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).M) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) (fixed ℕ) (by
                                                                              (set_option backward.isDefEq.respectTransparency false in
                                                                               have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Inv.Scale) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _
                                                                                 (fun ρ => Inv.Scale) (fixed Inv.Scale) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.M) _
                                                                                 (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Inv.Scale) q6 :)
                                                                               exact Transfer.doneClose _ _ q8))) = M ∧ 
                                                      (Transfer.Prog.read ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).B) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I)
                                                         (fixed ℝ) (by
                                                          (set_option backward.isDefEq.respectTransparency false in
                                                           have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Inv.Scale) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale)
                                                             (fixed Inv.Scale) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.B) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :);
                                                             (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Inv.Scale) q6 :)
                                                           exact Transfer.doneClose _ _ q8))) = B ∧ (Transfer.Prog.read ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).L) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) (fixed ℝ) (by
                                                                                                        (set_option backward.isDefEq.respectTransparency false in
                                                                                                         have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Inv.Scale) (q3 : Rep q1 I q2) =>
                                                                                                           have q4 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale) (fixed Inv.Scale) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                                           have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.L) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :);
                                                                                                           (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Inv.Scale) q6 :)
                                                                                                         exact Transfer.doneClose _ _ q8))) = L

theorem On.h {I} (h : On I) : (Transfer.Prog.read ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℝ) (fun ρ => Inv.Scale.H (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) (fixed ℝ) (by
                                  (set_option backward.isDefEq.respectTransparency false in
                                   have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Inv.Scale) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale) (fixed Inv.Scale) _ I _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Inv.Scale.H ρ.2) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Inv.Scale) q6 :)
                                   exact Transfer.doneClose _ _ q8))) = H := by
  unfold H
  rw [←h.1,←h.2.2.2.1]
  (suffices q0 : ∀ {I : Inv.Scale}, Inv.Scale.H I = Nat.cast I.M ^ I.J ^ 4 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q11 := fun (q4 : ShelfModel.Stage) => have q9 := (fun (q5 : ShelfModel.Sample → Inv.Scale) (q6 : Rep q4 I q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale) (fixed Inv.Scale) _ I _ q5
        (@Transfer.Prog.models_empty q4) q6 :); have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Inv.Scale.H ρ.2) _ (fixed ℝ) _ q7 (@Transfer.tr_std q4 Type ℝ) :); (Transfer.doneBase q4 _ q8 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type Inv.Scale) q9 :)
      let q14 := Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I
      have q22 := fun (q15 : ShelfModel.Stage) => have q20 := (fun (q16 : ShelfModel.Sample → Inv.Scale) (q17 : Rep q15 I q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale) (fixed Inv.Scale) _ I _ q16
        (@Transfer.Prog.models_empty q15) q17 :); have q19 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.M) _ (fixed ℕ) _ q18 (@Transfer.tr_std q15 Type ℕ) :); (Transfer.doneBase q15 _ q19 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type Inv.Scale) q20 :)
      have q23 := Transfer.doneClose _ _ q22
      let q24 := Transfer.Prog.read ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => ρ.2.M) q14 (fixed ℕ) q23
      let q25 : (Hy ℝ) := hnatCast q24
      have q33 := fun (q26 : ShelfModel.Stage) => have q31 := (fun (q27 : ShelfModel.Sample → Inv.Scale) (q28 : Rep q26 I q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale) (fixed Inv.Scale) _ I _ q27
        (@Transfer.Prog.models_empty q26) q28 :); have q30 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.J) _ (fixed ℕ) _ q29 (@Transfer.tr_std q26 Type ℕ) :); (Transfer.doneBase q26 _ q30 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type Inv.Scale) q31 :)
      have q34 := Transfer.doneClose _ _ q33
      let q35 := Transfer.Prog.read ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => ρ.2.J) q14 (fixed ℕ) q34
      let q36 := q35 ^ 4
      have q40 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 4 q35
      have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Inv.Scale) (q3 : Rep q1 I q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale) (fixed Inv.Scale) _ I _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q11) _ q12 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q24 _ (fun i => (q2 i).M)
        (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q12) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q24) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) (fixed ℝ) _ q25 _ (fun i => Nat.cast (q2 i).M) (@Transfer.Prog.models_empty q1) q38 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q35 _ (fun i => (q2 i).J) (@Transfer.Prog.models_empty q1)
        (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q12) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q36 _ (fun i => (q2 i).J ^ 4 :) q39 (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q41) :);
        have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℝ ℕ NPow.toPow q25 q36) _ q42 :); have q45 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q13 q43) (fun (q44 : ShelfModel.Sample) => @q0 (q2 q44)) :);
        (Transfer.doneBase q1 _ q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Inv.Scale) q46 :)
      exact Transfer.doneClose _ _ q48); clear I h; intro I); rfl

set_option maxHeartbeats 4000000 in
theorem start : ∃ I, On I := by
  have a : 10^6 ≤ J := by exact_mod_cast (show (10 : ℝˢ)^6 ≤ J by (set_option backward.isDefEq.respectTransparency false in
                                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                   let q3 : (Hy ℝ) := 10 ^ 6
                                                                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                   let q7 := Tropic.Step.one q6
                                                                   have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                                                   let q10 := Tropic.Step.two q6
                                                                   let q11 := Q 510000000
                                                                   let q12 : (Hy ℝ) := hnatCast N0 ^ 6
                                                                   let q13 : (Hy ℝ) := hnatCast Geo.n
                                                                   let q14 := q13 ^ 128
                                                                   let q15 : (Tropic.Basis q6) := { base := 6504461, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => 10))
                                                                                                      (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q3) fun h => hnatCast N0) (Tropic.fork q6 5 (fun h => q12) fun h => q13))) (Tropic.fork q6 9
                                                                     (Tropic.fork q6 7 (fun h => q14) (Tropic.fork q6 8 (fun h => q13 ^ 1048576) fun h => Tropic.Op.sub q6 (hnatCast N0) q14)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h =>
                                                                     Tropic.Op.sub q6 (q13 ^ 1048576) q11) fun h => Tropic.Op.sub q6 q3 (hnatCast J)) (Tropic.fork q6 12 (fun h => hnatCast J) fun h => Tropic.Op.sub q6 (hnatCast J) q12))) }
                                                                   have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q15 0 q7 6504461 rfl rfl)
                                                                   have q17 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q16)
                                                                   have q20 := fun (q18 : Tropic.Good q6 false false 10) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 10) (Tropic.Step.of_zero _ _ true q18)
                                                                   have q21 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q15 2 10 6504461 rfl rfl) _ _ (Tropic.spot_intro q6 q15 3 q3 6504461 rfl rfl) _ rfl q20
                                                                   have q22 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q21) 4096
                                                                   have q23 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q17 24573) _ q22
                                                                   have q24 := Tropic.spot_intro q6 q15 4 (hnatCast N0) 6504461 rfl rfl
                                                                   have q26 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 9 _ 6504461 rfl rfl) q14 _
                                                                     (Tropic.spot_intro q6 q15 7 q14 6504461 rfl rfl) _ _ q24 (@Tropic.Op.subRow q6 _ q14)))
                                                                   have q27 := Tropic.spot_intro q6 q15 9 (Tropic.Op.sub q6 (hnatCast N0) q14) 6504461 rfl rfl
                                                                   have q28 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q14) Geo.N0_trigger)
                                                                   let q31 := Tropic.Step.zero q6
                                                                   have q34 := fun (q30 : Tropic.Good q6 true true q14) => have q32 := (Tropic.Step.of_zero q6 q13 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q13 q14 127 rfl)
                                                                     (@Tropic.Step.sign_zero q6 q14 (@Tropic.Step.pow_even q6 q13 q14 64 rfl) q30)) :);
                                                                     (@Iff.mp (0 < q13) (¬Tropic.Good q6 true true q13) (Tropic.Op.ltNot q6 q31 q13) (@And.left _ _ Geo.n_trigger) q32 :)
                                                                   have q36 := fun (q25 : ¬Tropic.Cmp q6 q10 q14 (hnatCast N0)) => have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6504461 4)))
                                                                     (Tropic.Lin.ofSmall _ _ true _ true _ _ q24 q25) (Tropic.Pack.spot (Nat.pow 6504461 9)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q27 q28) :);
                                                                     (Tropic.Lin.finish q6 q15 true q14 true (Tropic.Pack.spot (Nat.pow 6504461 7)) (Tropic.spot_intro q6 q15 7 q14 6504461 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6504461 9)) (Tropic.Pack.spot (Nat.pow 6504461 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 6504461 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6504461 4))) (Tropic.Pack.spot (Nat.pow 6504461 9))))
                                                                        (Tropic.Lin.plus _ _ _ _ _ q26 _ q29) 0 (@Tropic.checked q6 q15 _ 6504461 rfl rfl) q34 :)
                                                                   have q40 := fun (q37 : Tropic.Good q6 false false q14) => have q38 := (Tropic.Step.of_zero q6 q13 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q13 q14 127 rfl) q37) :);
                                                                     (@Iff.mp (0 < q13) (¬Tropic.Good q6 true true q13) (Tropic.Op.ltNot q6 q31 q13) (@And.left _ _ Geo.n_trigger) q38 :)
                                                                   have q41 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q40
                                                                   have q42 := Tropic.Mag.ofPow _ _ _ _ q24 _ _ (Tropic.spot_intro q6 q15 5 q12 6504461 rfl rfl) _ rfl q41
                                                                   have q43 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q42)
                                                                   have q46 := fun (q44 : Tropic.Good q6 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q6 true true q13) (Tropic.Op.ltNot q6 q31 q13) (@And.left _ _ Geo.n_trigger)
                                                                     (Tropic.Step.of_zero q6 q13 true q44)
                                                                   have q47 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q15 6 q13 6504461 rfl rfl) _ _ (Tropic.spot_intro q6 q15 7 q14 6504461 rfl rfl) _ rfl q46
                                                                   have q48 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q47)
                                                                   have q49 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q6 q15 q10 _ (@Tropic.Mag.ofPow q6 q15 q13 _ (Tropic.spot_intro q6 q15 6 q13 6504461 rfl rfl) _ _
                                                                     (@Tropic.spot_intro q6 q15 8 _ 6504461 rfl rfl) 1048576 rfl q46)) 3
                                                                   have q50 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q48 24576) _ q49
                                                                   have q51 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q43 4096) _ q50
                                                                   have q52 := Tropic.Mag.strong _ _ q10 _ _ _ (Tropic.spot_intro q6 q15 0 q7 6504461 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q11 6504461 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                     (@And.right _ _ (@Q_large _))) q9
                                                                   have q53 := Tropic.spot_intro q6 q15 8 (q13 ^ 1048576 :) 6504461 rfl rfl
                                                                   have q55 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 10 _ 6504461 rfl rfl) q11 _
                                                                     (Tropic.spot_intro q6 q15 1 q11 6504461 rfl rfl) _ _ q53 (@Tropic.Op.subRow q6 _ q11)))
                                                                   have q56 := Tropic.spot_intro q6 q15 10 (Tropic.Op.sub q6 (q13 ^ 1048576) q11 :) 6504461 rfl rfl
                                                                   have q57 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q11) (@And.right _ _ Geo.n_trigger))
                                                                   have q60 := fun (q54 : (¬Tropic.Cmp q6 q10 q11 (q13 ^ 1048576) :)) => have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6504461 8)))
                                                                     (Tropic.Lin.ofSmall _ _ true _ true _ _ q53 q54) (Tropic.Pack.spot (Nat.pow 6504461 10)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q56 q57) :);
                                                                     (Tropic.Lin.finish q6 q15 true q11 true (Tropic.Pack.spot (Nat.pow 6504461 1)) (Tropic.spot_intro q6 q15 1 q11 6504461 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6504461 10)) (Tropic.Pack.spot (Nat.pow 6504461 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 6504461 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6504461 8))) (Tropic.Pack.spot (Nat.pow 6504461 10))))
                                                                        (Tropic.Lin.plus _ _ _ _ _ q55 _ q58) 0 (@Tropic.checked q6 q15 _ 6504461 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 q31 q11) (@And.left _ _ (@Q_large _))) :)
                                                                   have q63 := fun (q61 : Tropic.Good q6 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 q31 q11) (@And.left _ _ (@Q_large _))
                                                                     (Tropic.Step.of_zero q6 q11 true q61)
                                                                   have q64 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 1 q11 6504461 rfl rfl) _ _ q53 (Classical.byContradiction q60) q63 (Tropic.Mag.rootMark q6 q10)
                                                                   have q65 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q52 2) _ (Tropic.Mag.times _ _ _ _ q64 3)
                                                                   have q67 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 11 _ 6504461 rfl rfl) _ _
                                                                     (@Tropic.spot_intro q6 q15 12 _ 6504461 rfl rfl) q3 _ (Tropic.spot_intro q6 q15 3 q3 6504461 rfl rfl) (@Tropic.Op.subRow q6 q3 _))) _ (@Tropic.Lin.rzNeg q6 q15 _
                                                                     (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 13 _ 6504461 rfl rfl) q12 _ (Tropic.spot_intro q6 q15 5 q12 6504461 rfl rfl) _ _
                                                                     (@Tropic.spot_intro q6 q15 12 _ 6504461 rfl rfl) (@Tropic.Op.subRow q6 _ q12)))
                                                                   have q74 := Tropic.spot_intro q6 q15 13 (Tropic.Op.sub q6 (hnatCast J) q12) 6504461 rfl rfl
                                                                   have q75 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q12) jtr)
                                                                   have q79 := fun (q77 : Tropic.Good q6 true true q12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q40 (@Iff.mp _ _
                                                                     (@Tropic.Step.pow_zero_link q6 _ q12 5 rfl) (@Tropic.Step.sign_zero q6 q12 (@Tropic.Step.pow_even q6 _ q12 3 rfl) q77))
                                                                   have q84 := fun (q82 : Tropic.Good q6 false false q12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q40 (@Iff.mp _ _
                                                                     (@Tropic.Step.pow_zero_link q6 _ q12 5 rfl) q82)
                                                                   have q90 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 10)
                                                                   have q92 := fun (q86 : ¬Tropic.Cmp q6 q10 10 q7) => have q87 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q15 0 q7 6504461 rfl rfl) q86 :);
                                                                     have q88 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6504461 0))) q87 10 :); have q89 := (Tropic.Lin.plus _ _ _ _ _
                                                                     (@Tropic.Lin.ofZero q6 q15 _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.rscale q6 q15 _ _ (Tropic.spot_intro q6 q15 2 10 6504461 rfl rfl) q7 _
                                                                     (Tropic.spot_intro q6 q15 0 q7 6504461 rfl rfl) 1 10 (Tropic.Op.castRow q6 10)))) _ q88 :);
                                                                     (Tropic.Lin.finish q6 q15 true 10 true (Tropic.Pack.spot (Nat.pow 6504461 2)) (Tropic.spot_intro q6 q15 2 10 6504461 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6504461 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6504461 0)) 10))))
                                                                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6504461 0))) 10)) q89 0 (@Tropic.checked q6 q15 _ 6504461 rfl rfl) q90 :)
                                                                   have q93 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 2 10 6504461 rfl rfl) _ _ (Tropic.spot_intro q6 q15 0 q7 6504461 rfl rfl)
                                                                     (Classical.byContradiction q92) q20 (Tropic.Mag.rootMark q6 q10)
                                                                   have q97 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q11 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                                   have q98 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6504461 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6504461 0))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6504461 0))) 24573) (Tropic.Pack.times
                                                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6504461 2)) 6) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6504461 3)))) 4096)) (Tropic.Pack.plus
                                                                     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6504461 4)) 6) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 6504461 5))))) 4096) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6504461 6)) 128)
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6504461 7))))) 24576) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6504461 6)) 1048576)
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6504461 8)))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 6504461 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6504461 0)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6504461 8))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6504461 1)))) 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6504461 4))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6504461 7)))) 24576) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6504461 3))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6504461 5)))) 4096) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6504461 0)) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 6504461 2)))) 24576)))))) 6504461 rfl rfl
                                                                   have q100 := fun (q1 : ¬q3 ≤ hnatCast J) => have q72 := (fun (q70 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q3 (hnatCast J))) => q1 (@Iff.mpr _ _
                                                                     (@Tropic.Op.leSub q6 q3 _) (@Tropic.Step.sign_cover q6 _ q70)) :); have q73 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q6 q15 11 _ 6504461 rfl rfl)
                                                                     (Classical.byContradiction q72) :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 6504461 11)) q73 (Tropic.Pack.spot (Nat.pow 6504461 13))
                                                                     (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q74 q75) :); have q81 := (fun (q66 : ¬Tropic.Cmp q6 q10 q12 q3) => have q68 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                     (Tropic.spot_intro q6 q15 3 q3 6504461 rfl rfl) q66 :); have q69 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q67) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 6504461 3))) q68 :); (Tropic.Lin.finish q6 q15 true q12 true (Tropic.Pack.spot (Nat.pow 6504461 5)) (Tropic.spot_intro q6 q15 5 q12 6504461 rfl rfl)
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6504461 11)) (Tropic.Pack.spot
                                                                     (Nat.pow 6504461 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6504461 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                     (Nat.pow 6504461 13)) (Tropic.Pack.spot (Nat.pow 6504461 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6504461 12)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 6504461 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6504461 11)) (Tropic.Pack.spot (Nat.pow 6504461 13)))) (Tropic.Lin.plus _ _ _ _ _ q69 _ q76) 0
                                                                     (@Tropic.checked q6 q15 _ 6504461 rfl rfl) q79 :) :); have q85 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 5 q12 6504461 rfl rfl) _ _
                                                                     (Tropic.spot_intro q6 q15 3 q3 6504461 rfl rfl) (Classical.byContradiction q81) q84 (Tropic.Mag.rootMark q6 q10) :); have q94 := (Tropic.Mag.plus _ _ _ _
                                                                     (Tropic.Mag.times _ _ _ _ q85 4096) _ (Tropic.Mag.times _ _ _ _ q93 24576) :); have q95 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q15 q10 _
                                                                     (@Tropic.Mag.weak q6 q15 q10 q10 q14 _ (Tropic.spot_intro q6 q15 7 q14 6504461 rfl rfl) _ _ q24 (Classical.byContradiction q36) q40
                                                                     (Tropic.Mag.rootMark q6 q10)) 24576) _ q94 :); have q96 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q23 _ q51) _ (Tropic.Mag.plus _ _ _ _ q65 _ q95) :);
                                                                     have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q7 6504461 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q11 6504461 rfl rfl) q97 q9 _ q96 q98 :);
                                                                     (Tropic.Mag.finish _ _ q99 :)
                                                                   exact Classical.byContradiction q100))
  have b : J ≤ l := by exact_mod_cast (show (J : ℝˢ) ≤ l by (set_option backward.isDefEq.respectTransparency false in
                                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                             have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                             let q7 := Ej 0
                                                             let q9 : (Hy ℝ) := hnatCast Geo.n
                                                             let q10 := q9 ^ 1048576
                                                             let q11 := Q 510000000
                                                             let q12 := Ej 15
                                                             let q13 := Tropic.Op.sub q4 q7 q12
                                                             let q14 : (Hy ℝ) := hnatCast N0
                                                             let q15 : (Tropic.Basis q4) := { base := 6422547, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q12)
                                                                                                (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q7) fun h => q7)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q11) fun h => q10)
                                                                                                (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q7 q11) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 q10 q11) fun h => q13)))) (Tropic.fork q4 13
                                                               (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (hnatCast J) (hnatCast l)) fun h => hnatCast l) (Tropic.fork q4 11 (fun h => hnatCast J) (Tropic.fork q4 12
                                                               (fun h => Tropic.Op.sub q4 (hnatCast J) (q14 ^ 6)) fun h => q14 ^ 6))) (Tropic.fork q4 15 (Tropic.fork q4 14 (fun h => Tropic.Op.sub q4 (hnatCast l) q12) fun h =>
                                                               Tropic.Op.sub q4 q14 (q9 ^ 128)) (Tropic.fork q4 16 (fun h => q9 ^ 128) (Tropic.fork q4 17 (fun h => q14) fun h => q9)))) }
                                                             have q16 := Tropic.spot_intro q4 q15 6 (Tropic.Op.sub q4 q7 q11) 6422547 rfl rfl
                                                             have q17 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro q4 q15 4 q11 6422547 rfl rfl) _ _ (Tropic.spot_intro q4 q15 3 q7 6422547 rfl rfl) (Tropic.Op.subRow q4 q7 q11)
                                                             have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q15 7 _ 6422547 rfl rfl) _ _ (Tropic.spot_intro q4 q15 4 q11 6422547 rfl rfl) _ _
                                                               (Tropic.spot_intro q4 q15 5 q10 6422547 rfl rfl) (Tropic.Op.subRow q4 q10 q11)
                                                             have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
                                                             have q22 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q7 q11)) (Tropic.Op.eqSub q4 q7 q11) (And.left (And.right (Ej_trigger 0)))
                                                             have q23 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q16 (Tropic.Step.of_zero _ _ false q22)
                                                             have q24 := Tropic.spot_intro q4 q15 7 (Tropic.Op.sub q4 q10 q11) 6422547 rfl rfl
                                                             have q25 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q10 q11) (@And.right _ _ Geo.n_trigger))
                                                             have q26 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 6422547 6)) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 7)))
                                                               (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q24 q25)
                                                             let q28 := Tropic.Step.zero q4
                                                             have q31 := fun (q27 : Tropic.Good q4 true true q10) => have q29 := (Tropic.Step.of_zero q4 q9 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q9 q10 1048575 rfl)
                                                               (@Tropic.Step.sign_zero q4 q10 (@Tropic.Step.pow_even q4 q9 q10 524288 rfl) q27)) :);
                                                               (@Iff.mp (0 < q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 q28 q9) (@And.left _ _ Geo.n_trigger) q29 :)
                                                             have q33 := fun (q8 : ¬Tropic.Promo q4 true q10 q7) => have q20 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 3 q7 6422547 rfl rfl) q8 :);
                                                               have q21 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 3))) q20 :);
                                                               (Tropic.Lin.finish q4 q15 true q10 true (Tropic.Pack.spot (Nat.pow 6422547 5)) (@Tropic.spot_intro q4 _ 5 q10 6422547 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 6)) (Tropic.Pack.spot (Nat.pow 6422547 4))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 6422547 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 7)) (Tropic.Pack.spot (Nat.pow 6422547 4))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 6422547 5))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 6))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 7))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q26) 0 (@Tropic.checked q4 q15 _ 6422547 rfl rfl) q31 :)
                                                             have q34 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q33)
                                                             have q38 := fun (q35 : Tropic.Good q4 false false q10) => have q36 := (Tropic.Step.of_zero q4 q9 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q9 q10 1048575 rfl) q35) :);
                                                               (@Iff.mp (0 < q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 q28 q9) (@And.left _ _ Geo.n_trigger) q36 :)
                                                             let q39 := Tropic.Step.two q4
                                                             have q40 := Tropic.spot_intro q4 q15 2 (Tropic.Step.cost q4 q7) 6422547 rfl rfl
                                                             have q41 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q4 q15 3 q7 6422547 rfl rfl) _ _ q40 (Tropic.Step.cost_lb q4 q7) (Tropic.Step.cmp_link _ q39 _ _ q34 q38)
                                                               (Tropic.Mag.twoMark q4 q7)
                                                             have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 6422547 rfl rfl) (@Tropic.Mag.rootMark q4 _)) _ q41
                                                             have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 _ 6422547 rfl rfl))) _ q42
                                                             have q46 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q10 q11) (@And.right _ _ Geo.n_trigger))
                                                             have q50 := fun (q44 : ¬Tropic.Cmp q4 q39 q11 q10) => have q45 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q15 5 q10 6422547 rfl rfl) q44 :);
                                                               have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 5))) q45 (Tropic.Pack.spot (Nat.pow 6422547 7))
                                                               (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q24 q46) :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q15 _ q11 _ (@Tropic.Lin.rzNeg q4 q15 _ q18)) _ q47 :);
                                                               (Tropic.Lin.finish q4 q15 true q11 true (Tropic.Pack.spot (Nat.pow 6422547 4)) (Tropic.spot_intro q4 q15 4 q11 6422547 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 7)) (Tropic.Pack.spot (Nat.pow 6422547 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 5)))))
                                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 5))) (Tropic.Pack.spot (Nat.pow 6422547 7)))) q48 0 (@Tropic.checked q4 q15 _ 6422547 rfl rfl)
                                                                  (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q28 q11) (@And.left _ _ (@Q_large _))) :)
                                                             have q53 := fun (q51 : Tropic.Good q4 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 q28 q11) (@And.left _ _ (@Q_large _))
                                                               (Tropic.Step.of_zero q4 q11 true q51)
                                                             have q54 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 4 q11 6422547 rfl rfl) _ _ (Tropic.spot_intro q4 q15 5 q10 6422547 rfl rfl) (Classical.byContradiction q50) q53
                                                               (Tropic.Mag.twoMark q4 q7)
                                                             have q55 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q4 q15 5 q10 6422547 rfl rfl) _ _ (Tropic.spot_intro q4 q15 3 q7 6422547 rfl rfl) q34 q38 (Tropic.Mag.twoMark q4 q7)
                                                             have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 q13 _ (@Tropic.spot_intro q4 q15 8 q13 6422547 rfl rfl) q12 _
                                                               (Tropic.spot_intro q4 q15 1 q12 6422547 rfl rfl) q7 _ (Tropic.spot_intro q4 q15 3 q7 6422547 rfl rfl) (@Tropic.Op.subRow q4 q7 q12))) _ q17
                                                             have q59 := Tropic.spot_intro q4 q15 0 (Tropic.Step.one q4) 6422547 rfl rfl
                                                             have q60 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.ofOne _ _ _ q59)
                                                             have q61 := Tropic.spot_intro q4 q15 13 (q14 ^ 6 :) 6422547 rfl rfl
                                                             have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 12 _ 6422547 rfl rfl) _ _ q61 _ _ (@Tropic.spot_intro q4 q15 11 _ 6422547 rfl rfl)
                                                               (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 14 _ 6422547 rfl rfl) q12 _
                                                               (Tropic.spot_intro q4 q15 1 q12 6422547 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 10 _ 6422547 rfl rfl) (@Tropic.Op.subRow q4 _ q12)))
                                                             have q65 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 9 _ 6422547 rfl rfl) _ _
                                                               (@Tropic.spot_intro q4 q15 10 _ 6422547 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 11 _ 6422547 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ q64
                                                             have q66 := Tropic.Lin.rzPlus _ _ _ q65 _ (@Tropic.Lin.rzPlus q4 q15 _ (@Tropic.Lin.radd q4 q15 q13 _ (Tropic.spot_intro q4 q15 8 q13 6422547 rfl rfl) q12 _
                                                               (Tropic.spot_intro q4 q15 1 q12 6422547 rfl rfl) q7 _ (Tropic.spot_intro q4 q15 3 q7 6422547 rfl rfl) (@Tropic.Op.subRow q4 q7 q12)) _ q19)
                                                             have q72 := Tropic.spot_intro q4 q15 12 (Tropic.Op.sub q4 (hnatCast J) (q14 ^ 6) :) 6422547 rfl rfl
                                                             have q73 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ _) jtr)
                                                             have q75 := Tropic.spot_intro q4 q15 14 (Tropic.Op.sub q4 (hnatCast l) q12) 6422547 rfl rfl
                                                             have q76 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q12) (@EjN_cast _))
                                                             have q77 := @Iff.mp _ (Tropic.Good q4 true true q13) (Tropic.Op.leSub q4 q7 q12) (@And.left _ _ (@Ej_trigger _))
                                                             have q78 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q15 8 q13 6422547 rfl rfl) q77
                                                             have q79 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 6422547 14)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q75 q76) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 6422547 8))) q78
                                                             have q88 := Tropic.spot_intro q4 q15 16 (q9 ^ 128 :) 6422547 rfl rfl
                                                             have q91 := fun (q89 : Tropic.Good q4 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q4 true true q9) (Tropic.Op.ltNot q4 q28 q9) (@And.left _ _ Geo.n_trigger)
                                                               (Tropic.Step.of_zero q4 q9 true q89)
                                                             have q92 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q15 18 q9 6422547 rfl rfl) _ _ q88 _ rfl q91
                                                             have q93 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q7 _ q92) 24576
                                                             have q94 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q4 q15 q7 _ (@Tropic.Mag.negUnit q4 q15 _ (@Tropic.Mag.ofPow q4 q15 q9 _
                                                               (Tropic.spot_intro q4 q15 18 q9 6422547 rfl rfl) q10 _ (Tropic.spot_intro q4 q15 5 q10 6422547 rfl rfl) 1048576 rfl q91))) 3
                                                             have q95 := Tropic.Mag.marked _ _ _ _ _ q40 (Tropic.Mag.rootMark q4 q7)
                                                             have q96 := Tropic.Mag.plus _ _ _ _ q94 _ (Tropic.Mag.times _ _ _ _ q95 3)
                                                             have q98 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 15 rfl)
                                                             have q99 := @Iff.mp _ (¬Tropic.Cmp q4 q7 q12 (Tropic.Step.one q4)) (@Iff.refl _) q98
                                                             have q100 := Tropic.Mag.strong _ _ q7 _ _ _ q59 _ _ (Tropic.spot_intro q4 q15 1 q12 6422547 rfl rfl) q99 q6
                                                             have q101 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q100 4095) _ (@Tropic.Mag.times q4 q15 q7 _ q55 3)
                                                             have q102 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q15 q7 _ q41 3) _ q101
                                                             have q104 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 9 _ 6422547 rfl rfl) _ _
                                                               (@Tropic.spot_intro q4 q15 10 _ 6422547 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 11 _ 6422547 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.radd q4 q15 _ _ q72 _ _ q61 _ _
                                                               (@Tropic.spot_intro q4 q15 11 _ 6422547 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                                                             have q105 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 _ _ q75 q12 _ (Tropic.spot_intro q4 q15 1 q12 6422547 rfl rfl) _ _
                                                               (@Tropic.spot_intro q4 q15 10 _ 6422547 rfl rfl) (@Tropic.Op.subRow q4 _ q12))) _ (@Tropic.Lin.rzPlus q4 q15 _ (@Tropic.Lin.radd q4 q15 q13 _
                                                               (Tropic.spot_intro q4 q15 8 q13 6422547 rfl rfl) q12 _ (Tropic.spot_intro q4 q15 1 q12 6422547 rfl rfl) q7 _ (Tropic.spot_intro q4 q15 3 q7 6422547 rfl rfl)
                                                               (@Tropic.Op.subRow q4 q7 q12)) _ (Tropic.Lin.rzNeg _ _ _ q17))
                                                             have q106 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q104 _ q105)
                                                             have q108 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 12))) (@Tropic.Lin.ofGood q4 q15 _ q13 _ _ _ q72 q73) (Tropic.Pack.spot
                                                               (Nat.pow 6422547 14)) (@Tropic.Lin.ofGood q4 q15 _ q13 _ _ _ q75 q76)
                                                             have q111 := fun (q109 : ¬Tropic.Good q4 true false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 q28 q11) (@And.left _ _ (@Q_large _))
                                                               (Tropic.Step.sign_cover _ _ q109)
                                                             have q112 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q4 q15 4 q11 6422547 rfl rfl) (Classical.byContradiction q111)
                                                             have q113 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 6422547 4)) q112 (Tropic.Pack.spot (Nat.pow 6422547 6)) (@Tropic.Lin.ofGood q4 q15 _ q13 _ _ _ q16
                                                               (Tropic.Step.of_zero _ _ false q22))
                                                             have q123 := Tropic.spot_intro q4 q15 15 (Tropic.Op.sub q4 q14 (q9 ^ 128) :) 6422547 rfl rfl
                                                             have q124 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q14 _) Geo.N0_trigger)
                                                             have q136 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 0))))
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6422547 0)) 4096) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
                                                               (Tropic.Pack.spot (Nat.pow 6422547 17)) 6) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 13)))) 4096)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6422547 18)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 16)))) 24576) (Tropic.Pack.plus (Tropic.Pack.times
                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6422547 18)) 1048576) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 5))))) 3)
                                                               (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 2))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                               (Nat.pow 6422547 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 3)))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 1))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 0)))) 4095) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 6422547 5)))) 3))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 6422547 1)))) 4096) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 13)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 6422547 8)))) 4096) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 16)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 6422547 17)))) 24576)))))) 6422547 rfl rfl
                                                             have q147 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 0))))
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 2))) (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 6422547 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 5))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 6422547 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 1)))))))) 6422547 rfl rfl
                                                             have q149 := fun (q1 : ¬LE.le (α := Hy ℝ) (hnatCast J) (hnatCast l)) => have q69 := (fun (q67 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (hnatCast J) (hnatCast l))) => q1
                                                               (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _) (@Tropic.Step.sign_cover q4 _ q67)) :); have q70 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q4 q15 9 _ 6422547 rfl rfl)
                                                               (Classical.byContradiction q69) :); have q71 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q66) (Tropic.Pack.spot (Nat.pow 6422547 9)) q70 :); have q82 := (fun
                                                               (q63 : (¬Tropic.Cmp q4 q39 q10 (q14 ^ 6) :)) => have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 13)))
                                                               (Tropic.Lin.ofSmall _ _ true _ true _ _ q61 q63) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 12))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q72 q73) :);
                                                               have q80 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q71 _ q74) _ (Tropic.Lin.plus _ _ _ _ _ q79 _ q26) :); (Tropic.Lin.finish q4 q15 true q10 true
                                                               (Tropic.Pack.spot (Nat.pow 6422547 5)) (Tropic.spot_intro q4 q15 5 q10 6422547 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 9)) (Tropic.Pack.spot (Nat.pow 6422547 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 6422547 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 12)) (Tropic.Pack.spot (Nat.pow 6422547 13))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 6422547 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 14)) (Tropic.Pack.spot (Nat.pow 6422547 1)))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 8)) (Tropic.Pack.spot
                                                               (Nat.pow 6422547 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                               (Nat.pow 6422547 6)) (Tropic.Pack.spot (Nat.pow 6422547 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                               (Nat.pow 6422547 7)) (Tropic.Pack.spot (Nat.pow 6422547 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 5))))))) (Tropic.Pack.spot (Nat.pow 6422547 9)))
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 12))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 6422547 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 6)) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 6422547 7)))))) q80 0 (@Tropic.checked q4 q15 _ 6422547 rfl rfl) q31 :) :); have q84 := (fun (q62 : Tropic.Good q4 false false q14) =>
                                                               Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q82) q38 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q4 q14 _ 5 rfl) q62) :); have q85 := (Tropic.Mag.ofPow _ _ _ _
                                                               (Tropic.spot_intro q4 q15 17 q14 6422547 rfl rfl) _ _ q61 _ rfl q84 :); have q86 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q7 _ q85) 4096 :);
                                                               have q87 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q60 4096) _ q86 :); have q97 := (Tropic.Mag.plus _ _ _ _ q87 _ (Tropic.Mag.plus _ _ _ _ q93 _ q96) :);
                                                               have q129 := (fun (q127 : Tropic.Good q4 true true q14) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q82) q38 (@Iff.mpr _ _
                                                               (@Tropic.Step.pow_zero_link q4 q14 _ 5 rfl) (@Tropic.Step.sign_zero q4 q14 (@trop_hnatCast N0) q127)) :); have q131 := (fun (q122 : (¬Tropic.Cmp q4 q39 q14 (q9 ^ 128) :)) =>
                                                               have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 16))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q88 q122) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 6422547 15))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q123 q124) :); have q126 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q15 _ q14 _
                                                               (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 15 _ 6422547 rfl rfl) _ _ q88 q14 _ (Tropic.spot_intro q4 q15 17 q14 6422547 rfl rfl)
                                                               (@Tropic.Op.subRow q4 q14 _))) _ q125 :); (Tropic.Lin.finish q4 q15 true q14 true (Tropic.Pack.spot (Nat.pow 6422547 17)) (Tropic.spot_intro q4 q15 17 q14 6422547 rfl rfl)
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 15)) (Tropic.Pack.spot (Nat.pow 6422547 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 6422547 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 15))))) q126 0
                                                               (@Tropic.checked q4 q15 _ 6422547 rfl rfl) q129 :) :); have q132 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 17 q14 6422547 rfl rfl) _ _ q88
                                                               (Classical.byContradiction q131) q84 (Tropic.Mag.twoMark q4 q7) :); have q138 := (fun (q58 : Tropic.Cmp q4 q39 q12 q13) => have q117 := (fun
                                                               (q115 : Tropic.Good q4 true false q13) => Tropic.Step.cmp_link _ _ _ _ q58 (Tropic.Step.cmp_z _ _ _ _ q99) (Tropic.Step.sign_zero _ _ q115 q77) :); have q119 := (fun
                                                               (q103 : (¬Tropic.Cmp q4 q39 q13 (q14 ^ 6) :)) => have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 6422547 9)) (@Tropic.Lin.ofGood q4 q15 _ q13 _ _ _
                                                               (@Tropic.spot_intro q4 q15 9 _ 6422547 rfl rfl) (Classical.byContradiction q69)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 13)))
                                                               (Tropic.Lin.ofSmall _ _ true _ true _ _ q61 q103) :); have q114 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q106 _ q107) _
                                                               (Tropic.Lin.plus _ _ _ _ _ q108 _ q113) :); (Tropic.Lin.finish q4 q15 true q13 false (Tropic.Pack.spot (Nat.pow 6422547 8)) (Tropic.spot_intro q4 q15 8 q13 6422547 rfl rfl)
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 9))
                                                               (Tropic.Pack.spot (Nat.pow 6422547 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 12))
                                                               (Tropic.Pack.spot (Nat.pow 6422547 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 6422547 14)) (Tropic.Pack.spot (Nat.pow 6422547 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 8)) (Tropic.Pack.spot (Nat.pow 6422547 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 3)))) (Tropic.Pack.swap
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 6)) (Tropic.Pack.spot (Nat.pow 6422547 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 3))))))))
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 6422547 12))) (Tropic.Pack.spot (Nat.pow 6422547 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 4)) (Tropic.Pack.spot
                                                               (Nat.pow 6422547 6))))) q114 0 (@Tropic.checked q4 q15 _ 6422547 rfl rfl) q117 :) :); have q120 := (Tropic.Step.cmp_link _ _ _ _ q58 (Tropic.Step.cmp_z _ _ _ _ q99) :);
                                                               have q121 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 8 q13 6422547 rfl rfl) _ _ q61 (Classical.byContradiction q119) q120 (Tropic.Mag.twoMark q4 q7) :);
                                                               have q133 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q121 4096) _ (Tropic.Mag.times _ _ _ _ q132 24576) :); have q134 := (Tropic.Mag.plus _ _ _ _
                                                               (@Tropic.Mag.times q4 q15 q7 _ (@Tropic.Mag.weak q4 q15 q7 q39 q12 _ (Tropic.spot_intro q4 q15 1 q12 6422547 rfl rfl) q13 _ (Tropic.spot_intro q4 q15 8 q13 6422547 rfl rfl) q58
                                                               (@Tropic.Step.cmp_z q4 q7 q12 _ q99) (Tropic.Mag.twoMark q4 q7)) 4096) _ q133 :); have q135 := (Tropic.Mag.plus _ _ _ _ q97 _ (Tropic.Mag.plus _ _ _ _ q102 _ q134) :);
                                                               have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _ q59 _ _ (Tropic.spot_intro q4 q15 1 q12 6422547 rfl rfl) q99 q6 _ q135 q136 :); (Tropic.Mag.finish _ _ q137 :) :);
                                                               have q139 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q15 8 q13 6422547 rfl rfl) q138 :); have q140 := (Tropic.Lin.plus _ _ _ _ _
                                                               (Tropic.Lin.ofZero _ _ false q12 _ q57) (Tropic.Pack.spot (Nat.pow 6422547 8)) q139 :); have q144 := (fun (q56 : ¬Tropic.Cmp q4 q39 q12 q11) =>
                                                               have q141 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q15 4 q11 6422547 rfl rfl) q56 :); have q142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 6422547 4))) q141 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 6))) (Tropic.Lin.ofGood _ _ false q12 true _ _ q16 q22) :);
                                                               (Tropic.Lin.finish q4 q15 false q12 true (Tropic.Pack.spot (Nat.pow 6422547 1)) (Tropic.spot_intro q4 q15 1 q12 6422547 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 8)) (Tropic.Pack.spot (Nat.pow 6422547 1))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 6422547 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6422547 6)) (Tropic.Pack.spot (Nat.pow 6422547 4))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 6422547 3))))) (Tropic.Pack.spot (Nat.pow 6422547 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6422547 4))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 6422547 6))))) (Tropic.Lin.plus _ _ _ _ _ q140 _ q142) 0 (@Tropic.checked q4 q15 _ 6422547 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q99) :) :);
                                                               have q145 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q12 6422547 rfl rfl) _ _ (Tropic.spot_intro q4 q15 4 q11 6422547 rfl rfl) (Classical.byContradiction q144)
                                                               (Tropic.Step.cmp_z _ _ _ _ q99) (Tropic.Mag.twoMark q4 q7) :); have q146 := (Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.plus _ _ _ _ q55 _ q145) :);
                                                               have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _ q59 _ _ (Tropic.spot_intro q4 q15 1 q12 6422547 rfl rfl) q99 q6 _ (Tropic.Mag.plus _ _ _ _ q43 _ q146) q147 :);
                                                               (Tropic.Mag.finish _ _ q148 :)
                                                             exact Classical.byContradiction q149))
  have c : (l : ℝˢ)^32 ≤ L := by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 : (Hy ℝ) := hnatCast l
                                  let q3 := q2 ^ 32
                                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                  have q8 := fun (q4 : Tropic.Good q6 false false (Tropic.Step.one q6)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                  let q9 := Ej 15
                                  let q10 := Ej 16
                                  let q11 := Q 510000000
                                  let q12 := Tropic.Op.sub q6 (Ej 0) q10
                                  let q13 : (Tropic.Basis q6) := { base := 201, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) (Tropic.fork q6 1 (fun h => q10) fun h => Tropic.Step.cost q6 q9))
                                                                     (Tropic.fork q6 3 (fun h => q9) (Tropic.fork q6 4 (fun h => q11) fun h => Tropic.Op.sub q6 (Ej 0) q11))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Ej 0)
                                    (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 (Ej 0) q9) fun h => q12)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Tropic.Op.sub q6 q3 q10) fun h => q3) (Tropic.fork q6 11 (fun h =>
                                    Tropic.Op.sub q6 q2 q9) fun h => q2))) }
                                  have q14 := Tropic.spot_intro q6 q13 0 (Tropic.Step.one q6) 201 rfl rfl
                                  have q15 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.ofOne _ _ _ q14)
                                  have q16 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q13 2 _ 201 rfl rfl) (Tropic.Mag.rootMark q6 q9)
                                  have q17 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 15 rfl)
                                  have q18 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) q9 (Tropic.Step.one q6)) (@Iff.refl _) q17
                                  let q19 := Tropic.Step.two q6
                                  have q20 := Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q6 q13 3 q9 201 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 2 _ 201 rfl rfl) (Tropic.Step.cost_lb q6 q9) (Tropic.Step.cmp_z _ _ _ _ q18)
                                    (Tropic.Mag.twoMark q6 q9)
                                  have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 5 _ 201 rfl rfl) q11 _ (Tropic.spot_intro q6 q13 4 q11 201 rfl rfl) _ _
                                    (@Tropic.spot_intro q6 q13 6 _ 201 rfl rfl) (@Tropic.Op.subRow q6 _ q11))) _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 7 _ 201 rfl rfl) q9 _ (Tropic.spot_intro q6 q13 3 q9 201 rfl rfl) _ _
                                    (@Tropic.spot_intro q6 q13 6 _ 201 rfl rfl) (@Tropic.Op.subRow q6 _ q9))
                                  have q25 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 (Ej 0) q11)) (Tropic.Op.eqSub q6 (Ej 0) q11) (And.left (And.right (Ej_trigger 0)))
                                  have q26 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q6 q13 5 _ 201 rfl rfl) (Tropic.Step.of_zero _ _ false q25)
                                  have q27 := Tropic.spot_intro q6 q13 7 (Tropic.Op.sub q6 (Ej 0) q9) 201 rfl rfl
                                  have q28 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Ej 0) q9)) (Tropic.Op.leSub q6 (Ej 0) q9) (@And.left _ _ (@Ej_trigger _))
                                  have q29 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 201 5)) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 7))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q27 q28)
                                  have q31 := fun (q21 : ¬Tropic.Promo q6 true q11 q9) => have q23 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q13 3 q9 201 rfl rfl) q21 :); have q24 := (Tropic.Lin.plus _ _ _ _ _
                                    (Tropic.Lin.ofZero _ _ true q11 _ q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 3))) q23 :);
                                    (Tropic.Lin.finish q6 q13 true q11 true (Tropic.Pack.spot (Nat.pow 201 4)) (Tropic.spot_intro q6 q13 4 q11 201 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 201 5)) (Tropic.Pack.spot (Nat.pow 201 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 201 7)) (Tropic.Pack.spot (Nat.pow 201 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 6))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 3)))) (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 201 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 7))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q29) 0 (@Tropic.checked q6 q13 _ 201 rfl rfl) (@Iff.mp _ _
                                    (@Tropic.Op.ltNot q6 _ q11) (@And.left _ _ (@Q_large _))) :)
                                  have q32 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31)
                                  have q35 := fun (q33 : Tropic.Good q6 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (@And.left _ _ (@Q_large _))
                                    (Tropic.Step.of_zero q6 q11 true q33)
                                  have q36 := Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q6 q13 4 q11 201 rfl rfl) _ _ (Tropic.spot_intro q6 q13 3 q9 201 rfl rfl) q32 q35 (Tropic.Mag.twoMark q6 q9)
                                  have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 q12 _ (@Tropic.spot_intro q6 q13 8 q12 201 rfl rfl) q10 _ (Tropic.spot_intro q6 q13 1 q10 201 rfl rfl) _ _
                                    (@Tropic.spot_intro q6 q13 6 _ 201 rfl rfl) (@Tropic.Op.subRow q6 _ q10))) _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 5 _ 201 rfl rfl) q11 _ (Tropic.spot_intro q6 q13 4 q11 201 rfl rfl) _ _
                                    (@Tropic.spot_intro q6 q13 6 _ 201 rfl rfl) (@Tropic.Op.subRow q6 _ q11))
                                  have q42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 8 q12 201 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q10 201 rfl rfl) _ _ (Tropic.spot_intro q6 q13 6 (Ej 0) 201 rfl rfl) (Tropic.Op.subRow q6
                                    (Ej 0) q10)
                                  have q43 := Tropic.Lin.rzPlus _ _ _ q42 _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 5 _ 201 rfl rfl) q11 _ (Tropic.spot_intro q6 q13 4 q11 201 rfl rfl) _ _
                                    (Tropic.spot_intro q6 q13 6 (Ej 0) 201 rfl rfl) (@Tropic.Op.subRow q6 _ q11)))
                                  have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 9 _ 201 rfl rfl) q10 _ (Tropic.spot_intro q6 q13 1 q10 201 rfl rfl) q3 _
                                    (Tropic.spot_intro q6 q13 10 q3 201 rfl rfl) (@Tropic.Op.subRow q6 q3 q10))) _ q43
                                  have q53 := fun (q51 : ¬Tropic.Good q6 true false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (@And.left _ _ (@Q_large _))
                                    (Tropic.Step.sign_cover _ _ q51)
                                  have q54 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q13 4 q11 201 rfl rfl) (Classical.byContradiction q53)
                                  have q55 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 201 4)) q54 (Tropic.Pack.spot (Nat.pow 201 5)) (@Tropic.Lin.ofGood q6 q13 _ q12 _ _ _ (@Tropic.spot_intro q6 q13 5 _ 201 rfl rfl)
                                    (Tropic.Step.of_zero _ _ false q25))
                                  have q58 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 15) 16 rfl)
                                  have q59 := @Iff.mp _ (¬Tropic.Cmp q6 q9 q10 (Tropic.Step.one q6)) (@Iff.refl _) q58
                                  have q70 := Tropic.Mag.times _ _ _ _ q16 32
                                  have q75 := Tropic.spot_intro q6 q13 11 (Tropic.Op.sub q6 q2 q9) 201 rfl rfl
                                  have q76 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 q9) (@EjN_cast _))
                                  have q87 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 201 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 201 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 201 12)) 32) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 10)))) (Tropic.Pack.times
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 2))) 32))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 201 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 201 3)))) 32) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 201 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 201 10))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 8)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 201 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 12)))) 32))))) 201 rfl rfl
                                  have q93 := Tropic.spot_intro q6 q13 5 (Tropic.Op.sub q6 (Ej 0) q11) 201 rfl rfl
                                  have q94 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q93 (Tropic.Step.of_zero _ _ true q25)
                                  have q97 := @Iff.mp _ (Tropic.Good q6 true true q12) (Tropic.Op.leSub q6 (Ej 0) q10) (@And.left _ _ (@Ej_trigger _))
                                  have q98 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q6 q13 8 q12 201 rfl rfl) q97
                                  have q99 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 8))) q98 (Tropic.Pack.spot (Nat.pow 201 5)) q26
                                  have q103 := fun (q96 : ¬Tropic.Promo q6 true q11 q10) => have q100 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q13 1 q10 201 rfl rfl) q96 :); have q101 := (Tropic.Lin.plus _ _ _ _ _
                                    (@Tropic.Lin.ofZero q6 q13 _ q11 _ q43) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 1))) q100 :);
                                    (Tropic.Lin.finish q6 q13 true q11 true (Tropic.Pack.spot (Nat.pow 201 4)) (Tropic.spot_intro q6 q13 4 q11 201 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 201 8)) (Tropic.Pack.spot (Nat.pow 201 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 201 5)) (Tropic.Pack.spot (Nat.pow 201 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 1)))) (Tropic.Pack.plus
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 8))) (Tropic.Pack.spot (Nat.pow 201 5)))) (Tropic.Lin.plus _ _ _ _ _ q101 _ q99) 0 (@Tropic.checked q6 q13 _ 201 rfl rfl) (@Iff.mp _ _
                                    (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (@And.left _ _ (@Q_large _))) :)
                                  have q104 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q103)
                                  have q110 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 201 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 201 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 201 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 201 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 201 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 201 4))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 1)))))))) 201 rfl rfl
                                  have q112 := fun (q1 : ¬q3 ≤ L) => have q49 := (fun (q47 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q3 q10)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q3 q10) (@Tropic.Step.sign_cover q6 _ q47)) :);
                                    have q50 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q6 q13 9 _ 201 rfl rfl) (Classical.byContradiction q49) :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                    (Nat.pow 201 9)) q50 _ q55 :); have q89 := (fun (q39 : Tropic.Cmp q6 q19 q10 q12) => have q62 := (fun (q57 : Tropic.Good q6 true false q12) => have q60 := (Tropic.Step.sign_zero _ _ q57 (@Iff.mp _ _
                                    (@Tropic.Op.leSub q6 _ q10) (@And.left _ _ (@Ej_trigger _))) :); (Tropic.Step.cmp_link _ _ _ _ q39 (Tropic.Step.cmp_z _ _ _ _ q59) q60 :) :); have q64 := (fun (q41 : ¬Tropic.Cmp q6 q19 q12 q3) =>
                                    have q45 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q13 10 q3 201 rfl rfl) q41 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q44) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 201 10))) q45 :); (Tropic.Lin.finish q6 q13 true q12 false (Tropic.Pack.spot (Nat.pow 201 8)) (Tropic.spot_intro q6 q13 8 q12 201 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 201 9)) (Tropic.Pack.spot (Nat.pow 201 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 10)))))
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 201 8)) (Tropic.Pack.spot (Nat.pow 201 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 6)))) (Tropic.Pack.swap
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 201 5)) (Tropic.Pack.spot (Nat.pow 201 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 201 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 201 9)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 201 4)) (Tropic.Pack.spot (Nat.pow 201 5))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q56) 0
                                    (@Tropic.checked q6 q13 _ 201 rfl rfl) q62 :) :); have q65 := (Tropic.Step.cmp_link _ _ _ _ q39 (Tropic.Step.cmp_z _ _ _ _ q59) :); have q67 := (fun (q40 : Tropic.Good q6 false false q2) =>
                                    Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q65 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 q2 q3 31 rfl) q40) :); have q68 := (Tropic.Mag.ofPow _ _ _ _
                                    (Tropic.spot_intro q6 q13 12 q2 201 rfl rfl) _ _ (Tropic.spot_intro q6 q13 10 q3 201 rfl rfl) _ rfl q67 :); have q69 := (Tropic.Mag.ofUnit _ _ q9 _ q68 :); have q71 := (Tropic.Mag.plus _ _ _ _ q15 _
                                    (Tropic.Mag.plus _ _ _ _ q69 _ q70) :); have q72 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 8 q12 201 rfl rfl) _ _ (Tropic.spot_intro q6 q13 10 q3 201 rfl rfl)
                                    (Classical.byContradiction q64) q65 (Tropic.Mag.twoMark q6 q9) :); have q81 := (fun (q79 : Tropic.Good q6 true true q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q65 (@Iff.mpr _ _
                                    (@Tropic.Step.pow_zero_link q6 q2 q3 31 rfl) (@Tropic.Step.sign_zero q6 q2 (@trop_hnatCast _) q79)) :); have q83 := (fun (q73 : ¬Tropic.Cmp q6 q19 q2 q9) =>
                                    have q74 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q13 3 q9 201 rfl rfl) q73 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 3))) q74
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 11))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q75 q76) :); have q78 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q13 _ q2 _ (@Tropic.Lin.radd q6 q13 _ _
                                    (@Tropic.spot_intro q6 q13 11 _ 201 rfl rfl) q9 _ (Tropic.spot_intro q6 q13 3 q9 201 rfl rfl) q2 _ (Tropic.spot_intro q6 q13 12 q2 201 rfl rfl) (@Tropic.Op.subRow q6 q2 q9))) _ q77 :);
                                    (Tropic.Lin.finish q6 q13 true q2 true (Tropic.Pack.spot (Nat.pow 201 12)) (Tropic.spot_intro q6 q13 12 q2 201 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 201 11)) (Tropic.Pack.spot (Nat.pow 201 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 3))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 201 11))))) q78 0 (@Tropic.checked q6 q13 _ 201 rfl rfl) q81 :) :); have q84 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 12 q2 201 rfl rfl) _ _
                                    (Tropic.spot_intro q6 q13 3 q9 201 rfl rfl) (Classical.byContradiction q83) q67 (Tropic.Mag.twoMark q6 q9) :); have q85 := (Tropic.Mag.plus _ _ _ _ q72 _ (Tropic.Mag.times _ _ _ _ q84 32) :);
                                    have q86 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q13 q9 _ (@Tropic.Mag.times q6 q13 q9 _ q20 32) _ (@Tropic.Mag.weak q6 q13 q9 q19 q10 _ (Tropic.spot_intro q6 q13 1 q10 201 rfl rfl) q12 _
                                    (Tropic.spot_intro q6 q13 8 q12 201 rfl rfl) q39 (Tropic.Step.cmp_z _ _ _ _ q59) (Tropic.Mag.twoMark q6 q9))) _ q85 :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _
                                    (Tropic.spot_intro q6 q13 1 q10 201 rfl rfl) q59 q8 _ (Tropic.Mag.plus _ _ _ _ q71 _ q86) q87 :); (Tropic.Mag.finish _ _ q88 :) :); have q90 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                                    (Tropic.spot_intro q6 q13 8 q12 201 rfl rfl) q89 :); have q91 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q38) (Tropic.Pack.spot (Nat.pow 201 8)) q90 :); have q106 := (fun
                                    (q37 : ¬Tropic.Cmp q6 q19 q10 q11) => have q92 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q13 4 q11 201 rfl rfl) q37 :); have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 201 4))) q92 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 5))) q94 :); (Tropic.Lin.finish q6 q13 true q10 true (Tropic.Pack.spot (Nat.pow 201 1))
                                    (Tropic.spot_intro q6 q13 1 q10 201 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 201 8))
                                    (Tropic.Pack.spot (Nat.pow 201 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 201 5)) (Tropic.Pack.spot (Nat.pow 201 4)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 6))))) (Tropic.Pack.spot (Nat.pow 201 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 201 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 201 5))))) (Tropic.Lin.plus _ _ _ _ _ q91 _ q95) 0 (@Tropic.checked q6 q13 _ 201 rfl rfl) q104 :) :); have q107 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 1 q10 201 rfl rfl) _ _
                                    (Tropic.spot_intro q6 q13 4 q11 201 rfl rfl) (Classical.byContradiction q106) (Tropic.Step.cmp_z _ _ _ _ q59) (Tropic.Mag.twoMark q6 q9) :); have q108 := (Tropic.Mag.plus _ _ _ _ q20 _
                                    (Tropic.Mag.plus _ _ _ _ q36 _ q107) :); have q109 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q15 _ q16) _ q108 :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _
                                    (Tropic.spot_intro q6 q13 1 q10 201 rfl rfl) q59 q8 _ q109 q110 :); (Tropic.Mag.finish _ _ q111 :)
                                  exact Classical.byContradiction q112)
  have d : L^32 ≤ G := by (set_option backward.isDefEq.respectTransparency false in
                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                           have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                           have q7 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 15) 16 rfl)
                           have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 15) (Ej 16) (Tropic.Step.one q4)) (@Iff.refl _) q7
                           let q9 := Ej 55
                           let q10 := Tropic.Op.sub q4 (Ej 0) q9
                           let q11 := Q 510000000
                           let q12 : (Tropic.Basis q4) := { base := 137, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q9) fun h => Ej 16)) (Tropic.fork q4 3 (fun h =>
                                                              L ^ 32) (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Ej 16)) fun h => q10))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 (Ej 0) q11) (Tropic.fork q4 7
                             (fun h => q11) fun h => Ej 0)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (Ej 0) (Ej 16)) fun h => Tropic.Op.sub q4 (L ^ 32) (hnatCast G)) (Tropic.fork q4 11 (fun h => hnatCast G) fun h =>
                             Tropic.Op.sub q4 (hnatCast G) q9))) }
                           have q13 := Tropic.spot_intro q4 q12 3 (L ^ 32 :) 137 rfl rfl
                           have q14 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q12 2 (Ej 16) 137 rfl rfl) _ _ q13 _ (@Eq.refl (Hy ℝ) (L ^ 32 :)) (Tropic.Step.cmp_z _ _ _ _ q8)
                           have q15 := Tropic.spot_intro q4 q12 4 (Tropic.Step.cost q4 (Ej 16)) 137 rfl rfl
                           have q16 := Tropic.Mag.marked _ _ _ _ _ q15 (Tropic.Mag.rootMark q4 (Ej 16))
                           have q17 := Tropic.Mag.ofUnit _ _ (Ej 16) _ q14
                           have q18 := Tropic.Mag.times _ _ _ _ q16 32
                           have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 _ 137 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q17 _ q18)
                           let q21 := Tropic.Step.two q4
                           have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 6 _ 137 rfl rfl) q11 _ (@Tropic.spot_intro q4 q12 7 q11 137 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 8 _ 137 rfl rfl)
                             (@Tropic.Op.subRow q4 _ q11)) _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 q10 _ (Tropic.spot_intro q4 q12 5 q10 137 rfl rfl) q9 _ (Tropic.spot_intro q4 q12 1 q9 137 rfl rfl) _ _
                             (@Tropic.spot_intro q4 q12 8 _ 137 rfl rfl) (@Tropic.Op.subRow q4 _ q9)))
                           have q24 := Tropic.spot_intro q4 q12 0 (Tropic.Step.one q4) 137 rfl rfl
                           have q25 := Tropic.Mag.ofUnit _ _ (Ej 16) _ (Tropic.Mag.ofOne _ _ _ q24)
                           have q26 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q4 q12 2 (Ej 16) 137 rfl rfl) _ _ q15 (Tropic.Step.cost_lb q4 (Ej 16)) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q4 (Ej 16))
                           have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 9 _ 137 rfl rfl) _ _ (Tropic.spot_intro q4 q12 2 (Ej 16) 137 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 8 _ 137 rfl rfl)
                             (@Tropic.Op.subRow q4 _ _)) _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 6 _ 137 rfl rfl) q11 _ (Tropic.spot_intro q4 q12 7 q11 137 rfl rfl) _ _
                             (@Tropic.spot_intro q4 q12 8 _ 137 rfl rfl) (@Tropic.Op.subRow q4 _ q11)))
                           have q31 := Tropic.spot_intro q4 q12 9 (Tropic.Op.sub q4 (Ej 0) (Ej 16)) 137 rfl rfl
                           have q32 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) (Ej 16))) (Tropic.Op.leSub q4 (Ej 0) (Ej 16)) (@And.left _ _ (@Ej_trigger _))
                           have q33 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q11)) (Tropic.Op.eqSub q4 (Ej 0) q11) (And.left (And.right (Ej_trigger 15)))
                           have q34 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q4 q12 6 _ 137 rfl rfl) (Tropic.Step.of_zero _ _ false q33)
                           have q35 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 9))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q31 q32) (Tropic.Pack.spot (Nat.pow 137 6)) q34
                           have q37 := fun (q27 : ¬Tropic.Promo q4 true q11 (Ej 16)) => have q29 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q12 2 (Ej 16) 137 rfl rfl) q27 :); have q30 := (Tropic.Lin.plus _ _ _ _ _
                             (Tropic.Lin.ofZero _ _ true q11 _ q28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 2))) q29 :);
                             (Tropic.Lin.finish q4 q12 true q11 true (Tropic.Pack.spot (Nat.pow 137 7)) (Tropic.spot_intro q4 q12 7 q11 137 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 137 9)) (Tropic.Pack.spot (Nat.pow 137 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 137 6)) (Tropic.Pack.spot (Nat.pow 137 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 137 9))) (Tropic.Pack.spot (Nat.pow 137 6)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q35) 0 (@Tropic.checked q4 q12 _ 137 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q11) (@And.left _ _
                             (@Q_large _))) :)
                           have q38 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q37)
                           have q41 := fun (q39 : Tropic.Good q4 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q11) (@And.left _ _ (@Q_large _))
                             (Tropic.Step.of_zero q4 q11 true q39)
                           have q42 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q4 q12 7 q11 137 rfl rfl) _ _ (Tropic.spot_intro q4 q12 2 (Ej 16) 137 rfl rfl) q38 q41 (Tropic.Mag.twoMark q4 (Ej 16))
                           have q43 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 16) 55 rfl)
                           have q44 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 16) q9 (Tropic.Step.one q4)) (@Iff.refl _) q43
                           have q48 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 137 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 2))))
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 7)) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 137 1)))))))) 137 rfl rfl
                           have q50 := fun (q23 : Tropic.Cmp q4 q21 q9 q11) => have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q9 137 rfl rfl) _ _ (Tropic.spot_intro q4 q12 7 q11 137 rfl rfl) q23
                             (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.twoMark q4 (Ej 16)) :); have q46 := (Tropic.Mag.plus _ _ _ _ q26 _ (Tropic.Mag.plus _ _ _ _ q42 _ q45) :); have q47 := (Tropic.Mag.plus _ _ _ _
                             (Tropic.Mag.plus _ _ _ _ q25 _ q16) _ q46 :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q4 q12 1 q9 137 rfl rfl) q44 q6 _ q47 q48 :); (Tropic.Mag.finish _ _ q49 :)
                           have q51 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q12 7 q11 137 rfl rfl) q50
                           have q52 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q9 _ q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 7))) q51
                           have q54 := Tropic.Lin.ofGood _ _ false q9 true _ _ (@Tropic.spot_intro q4 q12 6 _ 137 rfl rfl) q33
                           have q57 := fun (q20 : ¬Tropic.Cmp q4 q21 q9 q10) => have q53 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q12 5 q10 137 rfl rfl) q20 :); have q55 := (Tropic.Lin.plus _ _ _ _
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 6))) q54 (Tropic.Pack.spot (Nat.pow 137 5)) q53 :);
                             (Tropic.Lin.finish q4 q12 false q9 true (Tropic.Pack.spot (Nat.pow 137 1)) (Tropic.spot_intro q4 q12 1 q9 137 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 137 6)) (Tropic.Pack.spot (Nat.pow 137 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 137 5)) (Tropic.Pack.spot (Nat.pow 137 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 7)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 137 6))) (Tropic.Pack.spot (Nat.pow 137 5)))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q55) 0 (@Tropic.checked q4 q12 _ 137 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q44) :)
                           have q58 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q9 137 rfl rfl) _ _ (Tropic.spot_intro q4 q12 5 q10 137 rfl rfl) (Classical.byContradiction q57) (Tropic.Step.cmp_z _ _ _ _ q44)
                             (Tropic.Mag.twoMark q4 (Ej 16))
                           have q60 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 10 _ 137 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 11 _ 137 rfl rfl) _ _ q13
                             (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 6 _ 137 rfl rfl) q11 _ (Tropic.spot_intro q4 q12 7 q11 137 rfl rfl) _ _
                             (@Tropic.spot_intro q4 q12 8 _ 137 rfl rfl) (@Tropic.Op.subRow q4 _ q11)))
                           have q61 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 5 q10 137 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q9 137 rfl rfl) _ _ (Tropic.spot_intro q4 q12 8 (Ej 0) 137 rfl rfl) (Tropic.Op.subRow q4 (Ej 0) q9)
                           have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q12 _ (@Tropic.Lin.radd q4 q12 _ _ (@Tropic.spot_intro q4 q12 12 _ 137 rfl rfl) q9 _ (Tropic.spot_intro q4 q12 1 q9 137 rfl rfl) _ _
                             (@Tropic.spot_intro q4 q12 11 _ 137 rfl rfl) (@Tropic.Op.subRow q4 _ q9))) _ q61
                           have q63 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q60 _ q62)
                           have q71 := fun (q69 : ¬Tropic.Good q4 true false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q11) (@And.left _ _ (@Q_large _))
                             (Tropic.Step.sign_cover _ _ q69)
                           have q72 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q12 7 q11 137 rfl rfl) (Classical.byContradiction q71)
                           have q73 := Tropic.spot_intro q4 q12 12 (Tropic.Op.sub q4 (hnatCast G) q9) 137 rfl rfl
                           have q74 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q9) (@EjN_cast _))
                           have q75 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 137 6)) (@Tropic.Lin.ofGood q4 q12 _ q10 _ _ _ (@Tropic.spot_intro q4 q12 6 _ 137 rfl rfl) (Tropic.Step.of_zero _ _ false q33)) (Tropic.Pack.spot
                             (Nat.pow 137 12)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q73 q74)
                           have q76 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 137 7)) q72 _ q75
                           have q81 := fun (q78 : Tropic.Good q4 true false q10) => have q79 := (Tropic.Step.sign_zero _ _ q78 (@Iff.mp _ _ (@Tropic.Op.leSub q4 _ q9) (@And.left _ _ (@Ej_trigger _))) :);
                             (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) (Tropic.Step.cmp_z _ _ _ _ q44) q79 :)
                           have q84 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) (Tropic.Step.cmp_z _ _ _ _ q44)
                           have q87 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 137 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 137 2)) 32) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 3)))) (Tropic.Pack.times (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 137 4))) 32))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 2)))) 32) (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 137 5)))))))) 137 rfl rfl
                           have q89 := fun (q1 : (¬L ^ 32 ≤ hnatCast G :)) => have q66 := (fun (q64 : (¬Tropic.Good q4 true false (Tropic.Op.sub q4 (L ^ 32) (hnatCast G)) :)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _)
                             (@Tropic.Step.sign_cover q4 _ q64)) :); have q67 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q4 q12 10 _ 137 rfl rfl) (Classical.byContradiction q66) :); have q83 := (fun
                             (q59 : (¬Tropic.Cmp q4 q21 q10 (L ^ 32) :)) => have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q59) (Tropic.Pack.spot
                             (Nat.pow 137 10)) q67 :); have q77 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q63 _ q68) _ q76 :); (Tropic.Lin.finish q4 q12 true q10 false (Tropic.Pack.spot (Nat.pow 137 5))
                             (Tropic.spot_intro q4 q12 5 q10 137 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 10))
                             (Tropic.Pack.spot (Nat.pow 137 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 6)) (Tropic.Pack.spot
                             (Nat.pow 137 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 12)) (Tropic.Pack.spot
                             (Nat.pow 137 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 5)) (Tropic.Pack.spot (Nat.pow 137 1))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 137 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 3))) (Tropic.Pack.spot (Nat.pow 137 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 7))
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 6)) (Tropic.Pack.spot (Nat.pow 137 12))))) q77 0 (@Tropic.checked q4 q12 _ 137 rfl rfl) q81 :) :); have q85 := (Tropic.Mag.weak _ _ _ _ _ _
                             (Tropic.spot_intro q4 q12 5 q10 137 rfl rfl) _ _ q13 (Classical.byContradiction q83) q84 (Tropic.Mag.twoMark q4 (Ej 16)) :); have q86 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q12 _ _
                             (@Tropic.Mag.weak q4 q12 _ _ _ _ (Tropic.spot_intro q4 q12 2 (Ej 16) 137 rfl rfl) _ _ q15 (@Tropic.Step.cost_lb q4 _) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.twoMark q4 _)) 32) _
                             (Tropic.Mag.plus _ _ _ _ q58 _ q85) :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q4 q12 1 q9 137 rfl rfl) q44 q6 _ (Tropic.Mag.plus _ _ _ _ q19 _ q86) q87 :);
                             (Tropic.Mag.finish _ _ q88 :)
                           exact Classical.byContradiction q89)
  have e : (G : ℝˢ)^64 ≤ M := by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 : (Hy ℝ) := hnatCast G
                                  let q3 := q2 ^ 64
                                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                  let q7 := Tropic.Step.one q6
                                  have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                  let q12 := Tropic.Step.two q6
                                  let q13 := Q 2000000000
                                  let q14 : (Tropic.Basis q6) := { base := 391, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q13) fun h => q2)) (Tropic.fork q6 3 (fun h => q3)
                                                                     (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 (Ej 55)) fun h => Ej 55))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Q 510000001) (Tropic.fork q6 7 (fun h =>
                                    Tropic.Step.cost q6 (Q 510000001)) fun h => Tropic.Op.sub q6 q3 (hnatCast M))) (Tropic.fork q6 9 (fun h => hnatCast M) (Tropic.fork q6 10 (fun h => Tropic.Op.sub q6 q13 (hnatCast M)) fun h =>
                                    Tropic.Op.sub q6 q2 (Ej 55)))) }
                                  have q15 := Tropic.spot_intro q6 q14 8 (Tropic.Op.sub q6 q3 (hnatCast M)) 391 rfl rfl
                                  have q16 := Tropic.spot_intro q6 q14 9 (hnatCast M) 391 rfl rfl
                                  have q17 := Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ (Tropic.spot_intro q6 q14 3 q3 391 rfl rfl) (Tropic.Op.subRow q6 q3 (hnatCast M))
                                  have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q14 10 _ 391 rfl rfl) _ _ q16 _ _ (Tropic.spot_intro q6 q14 1 q13 391 rfl rfl) (Tropic.Op.subRow q6 q13 (hnatCast M))
                                  have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
                                  have q26 := Tropic.spot_intro q6 q14 10 (Tropic.Op.sub q6 q13 (hnatCast M)) 391 rfl rfl
                                  have q27 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q13 (hnatCast M))) (Tropic.Op.leSub q6 q13 (hnatCast M)) (And.left large)
                                  have q31 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 2000000000 rfl
                                  have q32 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 510000001) q13 q7) (@Iff.refl _) (Q_gap q31)
                                  have q37 := Tropic.spot_intro q6 q14 4 (Tropic.Step.cost q6 (Ej 55)) 391 rfl rfl
                                  have q38 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Q 510000001) (Ej 55))
                                  have q39 := Tropic.Mag.marked _ _ _ _ _ q37 (Tropic.Mag.rightMark _ _ _ _ q38)
                                  have q42 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 16) 55 rfl)
                                  have q43 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 16) (Ej 55) q7) (@Iff.refl _) q42
                                  have q44 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Q 510000001) (Ej 55))
                                  have q45 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q6 q14 5 (Ej 55) 391 rfl rfl) _ _ q37 (Tropic.Step.cost_lb q6 (Ej 55)) (Tropic.Step.cmp_z _ _ _ _ q43) q44
                                  have q48 := Tropic.spot_intro q6 q14 11 (Tropic.Op.sub q6 q2 (Ej 55)) 391 rfl rfl
                                  have q49 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 _) (@EjN_cast _))
                                  have q61 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 391 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 391 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 391 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 391 2)) 64) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 391 3)))) (Tropic.Pack.times
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 391 4))) 64))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 391 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 391 5)))) 64) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 391 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 391 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 391 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 391 2)))) 64))))) 391 rfl rfl
                                  have q63 := Tropic.spot_intro q6 q14 6 (Q 510000001) 391 rfl rfl
                                  have q64 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 55) (Q 510000001) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Ej_trigger _)))
                                  have q65 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
                                  have q66 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 510000000) (Q 510000001) q7) (@Iff.refl _) (Q_gap q65)
                                  have q67 := Tropic.Mag.weak _ _ _ q12 _ _ q63 _ _ (@Tropic.spot_intro q6 q14 7 _ 391 rfl rfl) (Tropic.Step.cost_lb q6 (Q 510000001)) (Tropic.Step.cmp_z _ _ _ _ q66) q44
                                  have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q14 _ _ _ (@Tropic.spot_intro q6 q14 7 _ 391 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ _ q38)) _ q67
                                  have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q14 _ _ (@Tropic.Mag.ofOne q6 q14 _ (Tropic.spot_intro q6 q14 0 q7 391 rfl rfl))) _ q68
                                  have q70 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q7 391 rfl rfl) _ _ q63 q64 q9 _ q69 (@Tropic.checked q6 q14 _ 391 rfl rfl)
                                  have q72 := fun (q1 : ¬q3 ≤ hnatCast M) => have q24 := (fun (q22 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q3 (hnatCast M))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q3 _)
                                    (@Tropic.Step.sign_cover q6 _ q22)) :); have q25 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q15 (Classical.byContradiction q24) :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 391 8)) q25
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 391 10))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q26 q27) :); have q30 := (fun (q11 : ¬Tropic.Cmp q6 q12 q13 q3) =>
                                    have q20 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 3 q3 391 rfl rfl) q11 :); have q21 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q19) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 391 3))) q20 :); (Tropic.Lin.finish q6 q14 true q13 true (Tropic.Pack.spot (Nat.pow 391 1)) (@Tropic.spot_intro q6 _ 1 q13 391 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 391 8)) (Tropic.Pack.spot (Nat.pow 391 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 391 3)))))
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 391 10)) (Tropic.Pack.spot (Nat.pow 391 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 391 1))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 391 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 391 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 391 10))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q28) 0
                                    (@Tropic.checked q6 q14 _ 391 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q13) (@And.left _ _ (@Q_large _))) :) :); have q34 := (fun (q10 : Tropic.Good q6 false false q2) => Tropic.Step.cmp_link _ _ _ _
                                    (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q32) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 q2 q3 63 rfl) q10) :); have q35 := (Tropic.Mag.ofPow _ _ _ _
                                    (Tropic.spot_intro q6 q14 2 q2 391 rfl rfl) _ _ (Tropic.spot_intro q6 q14 3 q3 391 rfl rfl) _ (@Eq.refl (Hy ℝ) q3) q34 :); have q36 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Q 510000001)
                                    (Ej 55)) _ q35 :); have q40 := (Tropic.Mag.plus _ _ _ _ q36 _ (Tropic.Mag.times _ _ _ _ q39 64) :); have q41 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _
                                    (@Tropic.spot_intro q6 _ 0 q7 391 rfl rfl))) _ q40 :); have q54 := (fun (q52 : Tropic.Good q6 true true q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q32)
                                    (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 q2 q3 63 (@Eq.refl (Hy ℝ) q3)) (@Tropic.Step.sign_zero q6 q2 (@trop_hnatCast _) q52)) :); have q56 := (fun (q46 : ¬Tropic.Promo q6 true q2 (Ej 55)) =>
                                    have q47 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q14 5 (Ej 55) 391 rfl rfl) q46 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 391 5))) q47
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 391 11))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q48 q49) :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q14 _ q2 _ (@Tropic.Lin.radd q6 q14 _ _
                                    (@Tropic.spot_intro q6 q14 11 _ 391 rfl rfl) _ _ (Tropic.spot_intro q6 q14 5 (Ej 55) 391 rfl rfl) q2 _ (Tropic.spot_intro q6 q14 2 q2 391 rfl rfl) (@Tropic.Op.subRow q6 q2 _))) _ q50 :);
                                    (Tropic.Lin.finish q6 q14 true q2 true (Tropic.Pack.spot (Nat.pow 391 2)) (Tropic.spot_intro q6 q14 2 q2 391 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 391 11)) (Tropic.Pack.spot (Nat.pow 391 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 391 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 391 5))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 391 11))))) q51 0 (@Tropic.checked q6 q14 _ 391 rfl rfl) q54 :) :); have q57 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56) :);
                                    have q58 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q6 q14 2 q2 391 rfl rfl) _ _ (Tropic.spot_intro q6 q14 5 (Ej 55) 391 rfl rfl) q57 q34 q44 :); have q59 := (Tropic.Mag.plus _ _ _ _
                                    (@Tropic.Mag.weak q6 q14 _ q12 q13 _ (Tropic.spot_intro q6 q14 1 q13 391 rfl rfl) q3 _ (Tropic.spot_intro q6 q14 3 q3 391 rfl rfl) (Classical.byContradiction q30) (Tropic.Step.cmp_z _ _ _ _ q32) q44) _
                                    (Tropic.Mag.times _ _ _ _ q58 64) :); have q60 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q45 64) _ q59 :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                    (Tropic.spot_intro q6 q14 0 q7 391 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q13 391 rfl rfl) q32 q9 _ (Tropic.Mag.plus _ _ _ _ q41 _ q60) q61 :);
                                    (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q62 q70) :)
                                  exact Classical.byContradiction q72)
  have f : M ≤ 2^J := le_refl _
  have g : B ≤ l := by (set_option backward.isDefEq.respectTransparency false in
                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                        have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                        let q7 := Ej 1
                        let q8 := Ej 15
                        let q9 := Tropic.Op.sub q4 (Ej 0) q8
                        let q10 := Q 510000000
                        let q11 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q8) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q7)
                                                           (Tropic.fork q4 3 (fun h => q7) fun h => q9))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Op.sub q4 (Ej 0) q10) (Tropic.fork q4 6 (fun h => q10) fun h => Ej 0))
                          (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 q7 (hnatCast l)) (Tropic.fork q4 9 (fun h => hnatCast l) fun h => Tropic.Op.sub q4 (hnatCast l) q8))) }
                        have q12 := Tropic.spot_intro q4 q11 0 (Tropic.Step.one q4) 19 rfl rfl
                        have q13 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.ofOne _ _ _ q12)
                        have q14 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q11 2 _ 19 rfl rfl) (Tropic.Mag.rootMark q4 q7)
                        have q15 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 1 rfl)
                        have q16 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) q7 (Tropic.Step.one q4)) (@Iff.refl _) q15
                        let q17 := Tropic.Step.two q4
                        have q18 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q4 q11 3 q7 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 2 _ 19 rfl rfl) (Tropic.Step.cost_lb q4 q7) (Tropic.Step.cmp_z _ _ _ _ q16)
                          (Tropic.Mag.twoMark q4 q7)
                        have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 4 q9 19 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q8 19 rfl rfl) _ _ (Tropic.spot_intro q4 q11 7 (Ej 0) 19 rfl rfl) (Tropic.Op.subRow q4 (Ej 0) q8)
                        have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 5 _ 19 rfl rfl) q10 _ (@Tropic.spot_intro q4 q11 6 q10 19 rfl rfl) _ _
                          (@Tropic.spot_intro q4 q11 7 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ q10))) _ q20
                        have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 8 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 9 _ 19 rfl rfl) q7 _
                          (Tropic.spot_intro q4 q11 3 q7 19 rfl rfl) (@Tropic.Op.subRow q4 q7 _))) _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 5 _ 19 rfl rfl) q10 _
                          (Tropic.spot_intro q4 q11 6 q10 19 rfl rfl) _ _ (Tropic.spot_intro q4 q11 7 (Ej 0) 19 rfl rfl) (@Tropic.Op.subRow q4 _ q10)))
                        have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 _ _ (@Tropic.spot_intro q4 q11 10 _ 19 rfl rfl) q8 _ (Tropic.spot_intro q4 q11 1 q8 19 rfl rfl) _ _
                          (@Tropic.spot_intro q4 q11 9 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ q8))) _ q20
                        have q26 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q25)
                        have q33 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q10)) (Tropic.Op.eqSub q4 (Ej 0) q10) (And.left (And.right (Ej_trigger 55)))
                        have q34 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q4 q11 5 _ 19 rfl rfl) (Tropic.Step.of_zero _ _ false q33)
                        have q35 := Tropic.spot_intro q4 q11 10 (Tropic.Op.sub q4 (hnatCast l) q8) 19 rfl rfl
                        have q36 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q8) (@EjN_cast _))
                        have q37 := @Iff.mp _ (Tropic.Good q4 true true q9) (Tropic.Op.leSub q4 (Ej 0) q8) (@And.left _ _ (@Ej_trigger _))
                        have q38 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q11 4 q9 19 rfl rfl) q37
                        have q39 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q35 q36) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q38
                        have q40 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 5)) q34 _ q39
                        have q47 := fun (q45 : Tropic.Good q4 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q4 true true q10) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q10) (@And.left _ _ (@Q_large _))
                          (Tropic.Step.of_zero q4 q10 true q45)
                        have q49 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 1) 15 rfl)
                        have q50 := @Iff.mp _ (¬Tropic.Cmp q4 q7 q8 (Tropic.Step.one q4)) (@Iff.refl _) q49
                        have q54 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 19 1)))))))) 19 rfl rfl
                        have q70 := fun (q68 : ¬Tropic.Good q4 true false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q4 true true q10) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q10) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q68)
                        have q71 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q11 6 q10 19 rfl rfl) (Classical.byContradiction q70)
                        have q72 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 5)) (@Tropic.Lin.ofGood q4 q11 _ q9 _ _ _ (@Tropic.spot_intro q4 q11 5 _ 19 rfl rfl) (Tropic.Step.of_zero _ _ false q33)) (Tropic.Pack.spot
                          (Nat.pow 19 10)) (@Tropic.Lin.ofGood q4 q11 _ q9 _ _ _ q35 q36)
                        have q73 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 6)) q71 _ q72
                        have q83 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 19 4)))))))) 19 rfl rfl
                        have q85 := fun (q1 : ¬B ≤ hnatCast l) => have q30 := (fun (q28 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q7 (hnatCast l))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q7 _) (@Tropic.Step.sign_cover q4 _ q28)) :);
                          have q31 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q4 q11 8 _ 19 rfl rfl) (Classical.byContradiction q30) :); have q43 := (fun (q23 : ¬Tropic.Promo q4 true q10 q7) =>
                          have q27 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q11 3 q7 19 rfl rfl) q23 :); have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q27 (Tropic.Pack.spot
                          (Nat.pow 19 8)) q31 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q26 _ q32) _ q40 :); (Tropic.Lin.finish q4 q11 true q10 true (Tropic.Pack.spot (Nat.pow 19 6))
                          (Tropic.spot_intro q4 q11 6 q10 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8))
                          (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6)))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 1)))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 19 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 19 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))) q41 0 (@Tropic.checked q4 q11 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q10) (@And.left _ _ (@Q_large _))) :) :);
                          have q44 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q43) :); have q48 := (Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q4 q11 6 q10 19 rfl rfl) _ _
                          (Tropic.spot_intro q4 q11 3 q7 19 rfl rfl) q44 q47 (Tropic.Mag.twoMark q4 q7) :); have q56 := (fun (q22 : Tropic.Cmp q4 q17 q8 q10) => have q51 := (Tropic.Mag.weak _ _ _ _ _ _
                          (Tropic.spot_intro q4 q11 1 q8 19 rfl rfl) _ _ (Tropic.spot_intro q4 q11 6 q10 19 rfl rfl) q22 (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q4 q7) :); have q52 := (Tropic.Mag.plus _ _ _ _ q18 _
                          (Tropic.Mag.plus _ _ _ _ q48 _ q51) :); have q53 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q13 _ q14) _ q52 :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _
                          (Tropic.spot_intro q4 q11 1 q8 19 rfl rfl) q50 q6 _ q53 q54 :); (Tropic.Mag.finish _ _ q55 :) :); have q57 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q11 6 q10 19 rfl rfl) q56 :);
                          have q58 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q21) (Tropic.Pack.spot (Nat.pow 19 6)) q57 :); have q62 := (fun (q19 : ¬Tropic.Cmp q4 q17 q8 q9) =>
                          have q59 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q11 4 q9 19 rfl rfl) q19 :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 5)) (@Tropic.Lin.ofGood q4 q11 _ q8 _ _ _
                          (@Tropic.spot_intro q4 q11 5 _ 19 rfl rfl) q33) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q59 :); (Tropic.Lin.finish q4 q11 false q8 false (Tropic.Pack.spot (Nat.pow 19 1))
                          (Tropic.spot_intro q4 q11 1 q8 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot
                          (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 19 7))))) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Lin.plus _ _ _ _ _ q58 _ q60) 0
                          (@Tropic.checked q4 q11 _ 19 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q50) :) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q8 19 rfl rfl) _ _ (Tropic.spot_intro q4 q11 4 q9 19 rfl rfl)
                          (Classical.byContradiction q62) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q4 q7) :); have q76 := (fun (q74 : Tropic.Good q4 true false q9) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q62)
                          (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Step.sign_zero _ _ q74 q37) :); have q78 := (fun (q64 : ¬Tropic.Cmp q4 q17 q9 q7) => have q65 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                          (Tropic.spot_intro q4 q11 3 q7 19 rfl rfl) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q65 (Tropic.Pack.spot (Nat.pow 19 8))
                          (@Tropic.Lin.ofGood q4 q11 _ q9 _ _ _ (@Tropic.spot_intro q4 q11 8 _ 19 rfl rfl) (Classical.byContradiction q30)) :); have q67 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q11 _ q9 _
                          (Tropic.Lin.rzPlus _ _ _ q24 _ q25)) _ q66 :); (Tropic.Lin.finish q4 q11 true q9 false (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q4 q11 4 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))))
                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.spot (Nat.pow 19 8))))
                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 10))))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q73) 0
                          (@Tropic.checked q4 q11 _ 19 rfl rfl) q76 :) :); have q79 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q62) (Tropic.Step.cmp_z _ _ _ _ q50) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _
                          (Tropic.spot_intro q4 q11 4 q9 19 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 q7 19 rfl rfl) (Classical.byContradiction q78) q79 (Tropic.Mag.twoMark q4 q7) :); have q81 := (Tropic.Mag.plus _ _ _ _ q18 _
                          (Tropic.Mag.plus _ _ _ _ q63 _ q80) :); have q82 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q13 _ q14) _ q81 :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _
                          (Tropic.spot_intro q4 q11 1 q8 19 rfl rfl) q50 q6 _ q82 q83 :); (Tropic.Mag.finish _ _ q84 :)
                        exact Classical.byContradiction q85)
  have h : 1 ≤ B := by (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                        let q4 := Q 510000000
                        have q5 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (Ej 1)) (Tropic.fork q3 1 (fun h => Ej 1) fun h => Tropic.Step.one q3))
                                                             (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 1)) fun h => Ej 0) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) 3
                          (Tropic.Op.sub q3 (Ej 0) (Ej 1)) 15 rfl rfl
                        have q6 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (Ej 1)) (Tropic.fork q3 1 (fun h => Ej 1) fun h => Tropic.Step.one q3))
                                                             (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 1)) fun h => Ej 0) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) 1
                          (Ej 1) 15 rfl rfl
                        have q7 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (Ej 1)) (Tropic.fork q3 1 (fun h => Ej 1) fun h => Tropic.Step.one q3))
                                                             (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 1)) fun h => Ej 0) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) 4
                          (Ej 0) 15 rfl rfl
                        have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 (Ej 0) (Ej 1))
                        have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 5 _ 15 rfl rfl) q4 _ (@Tropic.spot_intro q3 _ 6 q4 15 rfl rfl) _ _ q7 (@Tropic.Op.subRow q3 _ q4))
                        have q10 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 15 rfl rfl)
                          (@Tropic.Op.subRow _ _ _))) _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                        have q11 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (Ej 1)) (Tropic.fork q3 1 (fun h => Ej 1) fun h => Tropic.Step.one q3))
                                                              (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 1)) fun h => Ej 0) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) 2
                          (Tropic.Step.one q3) 15 rfl rfl
                        have q12 := @Iff.mp _ (¬Tropic.Cmp q3 (Tropic.Step.two q3) q4 (Tropic.Step.one q3)) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                        have q13 := Tropic.Lin.plus q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (Ej 1)) (Tropic.fork q3 1 (fun h => Ej 1) fun h => Tropic.Step.one q3))
                                                            (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 1)) fun h => Ej 0) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) true q4
                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) (Tropic.Lin.ofZero _ _ true q4 _ q10) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 15 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q12)
                        have q17 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (Ej 1)) (Tropic.fork q3 1 (fun h => Ej 1) fun h => Tropic.Step.one q3))
                                                              (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 1)) fun h => Ej 0) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) 0
                          (Tropic.Op.sub q3 (Tropic.Step.one q3) (Ej 1)) 15 rfl rfl
                        have q19 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Ej 0) (Ej 1))) (Tropic.Op.leSub q3 (Ej 0) (Ej 1)) (@And.left _ _ (@Ej_trigger _))
                        have q20 := @Iff.mp _ (Tropic.Good q3 false false (Tropic.Op.sub q3 (Ej 0) q4)) (Tropic.Op.eqSub q3 (Ej 0) q4) (And.left (And.right (Ej_trigger 55)))
                        have q21 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (Ej 1)) (Tropic.fork q3 1 (fun h => Ej 1) fun h => Tropic.Step.one q3))
                                                              (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 1)) fun h => Ej 0) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) 5
                          (Tropic.Op.sub q3 (Ej 0) q4) 15 rfl rfl
                        have q22 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q21 (Tropic.Step.of_zero _ _ false q20)
                        have q23 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q5 q19) (Tropic.Pack.spot (Nat.pow 15 5)) q22
                        have q26 := fun (q1 : ¬1 ≤ B) => have q16 := (fun (q14 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (Tropic.Step.one q3) (Ej 1))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _)
                          (@Tropic.Step.sign_cover q3 _ q14)) :); have q18 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q17 (Classical.byContradiction q16) :); have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 0)) q18 _ q23 :);
                          (Tropic.Lin.finish q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (Ej 1)) (Tropic.fork q3 1 (fun h => Ej 1) fun h => Tropic.Step.one q3))
                                                     (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 1)) fun h => Ej 0) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) true q4 true
                             (Tropic.Pack.spot (Nat.pow 15 6)) (@Tropic.spot_intro _ _ 6 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot
                             (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 15 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 15 3))) (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q24) 0 (@Tropic.checked q3 _ _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ q4) (@And.left _ _ (@Q_large _))) :)
                        exact Classical.byContradiction q26)
  unfold On
  (suffices q0 : ∀ (capture : ℕ), HPow.hPow (α := ℕ) (Nat.cast (nat_lit 10)) (OfNat.ofNat (nat_lit 6)) ≤ capture → ∀ (capture_1 : ℕ), capture ≤ capture_1 → ∀ (capture_2 : ℝ), HPow.hPow (α := ℝ) (Nat.cast capture_1) (OfNat.ofNat
     (nat_lit 32)) ≤ capture_2 → ∀ (capture_3 : ℕ), capture_2 ^ OfNat.ofNat (nat_lit 32) ≤ Nat.cast capture_3 → ∀ (capture_4 : ℕ), HPow.hPow (α := ℝ) (Nat.cast capture_3) (OfNat.ofNat
     (nat_lit 64)) ≤ Nat.cast capture_4 → capture_4 ≤ HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) capture → ∀ capture_5 ≤ Nat.cast capture_1, OfNat.ofNat
     (nat_lit 1) ≤ capture_5 → ∃ (I : Inv.Scale), I.J = capture ∧ I.l = capture_1 ∧ I.G = capture_3 ∧ I.M = capture_4 ∧ I.B = capture_5 ∧ I.L = capture_2 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have q5 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 6 10
      let q21 := fixed ℝ
      have q22 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 32 (hnatCast l)
      have q35 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 32 L
      have q48 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 64 (hnatCast G)
      have q62 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q187 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 10 _ (fun i => Nat.cast 10) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 10)) :);
        have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((10 ^ 6 : (Obj.El (fixed ℕ))) :) _ ((fun i => Nat.cast 10 ^ 6 : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q1)
        (Transfer.Prog.rep_read _ _ _ _ _ q5 _ q6) :); have q185 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 J q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ q2 q7 q3 :);
        have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q8 :); have q184 := (fun (q10 : Reidx q1) (q11 : (∀ (i : ShelfModel.Sample), Nat.cast 10 ^ 6 ≤ q2 (q10.run i) :)) => have q14 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ J _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q182 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q10.stage (EjN 15) q12) =>
        have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ q12 q14 q13 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q181 := (fun (q17 : Reidx q10.stage)
        (q18 : ∀ (i : ShelfModel.Sample), q2 (q10.run (q17.run i)) ≤ q12 (q17.run i)) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ (fun i => q12 (q17.run i)) (@Transfer.Prog.models_empty q17.stage)
        (Rep.reidx q13 q17) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast l) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q21 _ (hnatCast l) _ (fun i => Nat.cast (q12
        (q17.run i))) (@Transfer.Prog.models_empty q17.stage) q24 :); have q26 := (@Transfer.Prog.models_empty q17.stage :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q21 _ ((hnatCast l ^ 32 : (Obj.El q21)) :) _ ((fun i => Nat.cast (q12 (q17.run i)) ^ 32 : (ShelfModel.Sample → ℝ)) :) q26 q27 :); have q179 := (fun (q19 : ShelfModel.Sample → ℝ) (q20 : Rep q17.stage (Ej 16) q19) =>
        have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q21 _ L _ q19 q28 q20 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q29 :); have q178 := (fun (q31 : Reidx q17.stage)
        (q32 : (∀ (i : ShelfModel.Sample), Nat.cast (q12 (q17.run (q31.run i))) ^ 32 ≤ q19 (q31.run i) :)) => have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q21 _ L _ (fun i => q19 (q31.run i)) (@Transfer.Prog.models_empty q31.stage)
        (Rep.reidx q20 q31) :); have q37 := (@Transfer.Prog.models_empty q31.stage :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q36 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q21 _ (L ^ 32 :) _ (fun i => q19
        (q31.run i) ^ 32 :) q37 q38 :); have q176 := (fun (q33 : ShelfModel.Sample → ℕ) (q34 : Rep q31.stage (EjN 55) q33) => have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ G _ q33 q37 q34 :);
        have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast G) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q21 _ (hnatCast G) _ (fun i => Nat.cast (q33 i)) q39 q41 :);
        have q43 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q42 :); have q175 := (fun (q44 : Reidx q31.stage) (q45 : (∀ (i : ShelfModel.Sample), q19 (q31.run (q44.run i)) ^ 32 ≤ Nat.cast (q33 (q44.run i)) :)) =>
        have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ G _ (fun i => q33 (q44.run i)) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx q34 q44) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast G) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q21 _ (hnatCast G) _ (fun i => Nat.cast (q33 (q44.run i))) (@Transfer.Prog.models_empty q44.stage) q50 :);
        have q52 := (@Transfer.Prog.models_empty q44.stage :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ q48 _ q51 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q21 _ ((hnatCast G ^ 64 : (Hy ℝ)) :) _ ((fun i => Nat.cast (q33
        (q44.run i)) ^ 64 : (ShelfModel.Sample → ℝ)) :) q52 q53 :); have q64 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q17) q31) q44 :); have q74 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q17) q31) q44 :); have q173 := (fun
        (q46 : ShelfModel.Sample → ℕ) (q47 : Rep q44.stage M q46) => have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ q46 q52 q47 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast M) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q21 _ (hnatCast M) _ (fun i => Nat.cast (q46 i)) q54 q56 :); have q58 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q57 :); have q172 := (fun (q59 : Reidx q44.stage) (q60 : ∀ (i : ShelfModel.Sample), HPow.hPow (α := ℝ) (Nat.cast (q33 (q44.run (q59.run i)))) (OfNat.ofNat (nat_lit 64)) ≤ Nat.cast (q46 (q59.run i))) =>
        have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ M _ (fun i => q46 (q59.run i)) (@Transfer.Prog.models_empty q59.stage) (Rep.reidx q47 q59) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _
        (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q59.stage) (@Transfer.tr_std q59.stage ℕ (Nat.cast 2)) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ (fun i => q2 (q10.run (q17.run (q31.run (q44.run
        (q59.run i)))))) q63 (Rep.reidx q64 q59) :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 J) _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ J : (Obj.El
        (fixed ℕ))) :) _ ((fun i => Nat.cast 2 ^ q2 (q10.run (q17.run (q31.run (q44.run (q59.run i))))) : (ShelfModel.Sample → ℕ)) :) q61 q66 :); have q68 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q67 :);
        have q152 := (Rep.reidx (Rep.reidx (Rep.reidx q20 q31) q44) q59 :); have q171 := (fun (q69 : Reidx q59.stage) (q70 : (∀ (i : ShelfModel.Sample), q46 (q59.run (q69.run i)) ≤ Nat.cast 2 ^ q2 (q10.run (q17.run (q31.run (q44.run
        (q59.run (q69.run i)))))) :)) => have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ l _ (fun i => q12 (q17.run (q31.run (q44.run (q59.run (q69.run i)))))) (@Transfer.Prog.models_empty q69.stage) (Rep.reidx
        (Rep.reidx q74 q59) q69) :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast l) _ q75 :); have q120 := (Rep.reidx (Rep.reidx (Rep.reidx q34 q44) q59) q69 :); have q169 := (fun
        (q71 : ShelfModel.Sample → ℝ) (q72 : Rep q69.stage (Ej 1) q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q21 _ B _ q71 (@Transfer.Prog.models_empty q69.stage) q72 :); have q77 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q21 _ (hnatCast l) _ (fun i => Nat.cast (q12 (q17.run (q31.run (q44.run (q59.run (q69.run i))))))) q73 q76 :); have q78 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q77 :); have q168 := (fun (q79 : Reidx q69.stage)
        (q80 : ∀ (i : ShelfModel.Sample), q71 (q79.run i) ≤ Nat.cast (q12 (q17.run (q31.run (q44.run (q59.run (q69.run (q79.run i)))))))) => have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q21 _ 1 _ (fun i => 1)
        (@Transfer.Prog.models_empty q79.stage) (@Transfer.tr_std q79.stage ℝ 1) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q21 _ B _ (fun i => q71 (q79.run i)) q81 (Rep.reidx q72 q79) :);
        have q83 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q82 :); have q131 := (Rep.reidx (Rep.reidx (Rep.reidx q47 q59) q69) q79 :); have q167 := (fun (q84 : Reidx q79.stage) (q85 : ∀ (i : ShelfModel.Sample), 1 ≤ q71
        (q79.run (q84.run i))) => have q153 := (Rep.reidx (Rep.reidx (Rep.reidx q152 q69) q79) q84 :); have q158 := (fun (q86 : Hy Inv.Scale) (q87 : Reidx q84.stage) (q88 : ShelfModel.Sample → Inv.Scale) (q89 : Rep q87.stage q86 q88) =>
        have q97 := (fun (q90 : ShelfModel.Stage) => have q95 := (fun (q91 : ShelfModel.Sample → Inv.Scale) (q92 : Rep q90 q86 q91) => have q93 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale) (fixed Inv.Scale) _ q86 _ q91
        (@Transfer.Prog.models_empty q90) q92 :); have q94 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.J) _ (fixed ℕ) _ q93 (@Transfer.tr_std q90 Type ℕ) :); (Transfer.doneBase q90 _ q94 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q90 Type Inv.Scale) q95 :) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale) (fixed Inv.Scale) _ q86 _ q88 (@Transfer.Prog.models_empty q87.stage) q89 :);
        have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q97) _ q98 :); have q100 := (Rep.reidx (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (@Rep.reidx _ _ _ J _ (Rep.reidx q64 q59) q69) q79) q84) q87 :);
        have q108 := (fun (q101 : ShelfModel.Stage) => have q106 := (fun (q102 : ShelfModel.Sample → Inv.Scale) (q103 : Rep q101 q86 q102) => have q104 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale) (fixed Inv.Scale) _ q86 _ q102
        (@Transfer.Prog.models_empty q101) q103 :); have q105 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.l) _ (fixed ℕ) _ q104 (@Transfer.tr_std q101 Type ℕ) :); (Transfer.doneBase q101 _ q105 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q101 Type Inv.Scale) q106 :) :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q108) _ q98 :); have q110 := (Transfer.tr_eq _ _ _ _ _ _ q109
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q74 q59) q69) q79) q84) q87) :); have q118 := (fun (q111 : ShelfModel.Stage) => have q116 := (fun (q112 : ShelfModel.Sample → Inv.Scale)
        (q113 : Rep q111 q86 q112) => have q114 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale) (fixed Inv.Scale) _ q86 _ q112 (@Transfer.Prog.models_empty q111) q113 :); have q115 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ =>
        ρ.2.G) _ (fixed ℕ) _ q114 (@Transfer.tr_std q111 Type ℕ) :); (Transfer.doneBase q111 _ q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q111 Type Inv.Scale) q116 :) :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q118) _ q98 :); have q121 := (Rep.reidx (Rep.reidx (Rep.reidx q120 q79) q84) q87 :); have q129 := (fun (q122 : ShelfModel.Stage) => have q127 := (fun (q123 : ShelfModel.Sample → Inv.Scale)
        (q124 : Rep q122 q86 q123) => have q125 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale) (fixed Inv.Scale) _ q86 _ q123 (@Transfer.Prog.models_empty q122) q124 :); have q126 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ =>
        ρ.2.M) _ (fixed ℕ) _ q125 (@Transfer.tr_std q122 Type ℕ) :); (Transfer.doneBase q122 _ q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q122 Type Inv.Scale) q127 :) :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q129) _ q98 :); have q132 := (Transfer.tr_eq _ _ _ _ _ _ q130 (Rep.reidx (Rep.reidx q131 q84) q87) :); have q140 := (fun (q133 : ShelfModel.Stage) => have q138 := (fun (q134 : ShelfModel.Sample → Inv.Scale)
        (q135 : Rep q133 q86 q134) => have q136 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale) (fixed Inv.Scale) _ q86 _ q134 (@Transfer.Prog.models_empty q133) q135 :); have q137 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        ρ.2.B) _ q21 _ q136 (@Transfer.tr_std q133 Type ℝ) :); (Transfer.doneBase q133 _ q137 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q133 Type Inv.Scale) q138 :) :); have q141 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q140) _ q98 :); have q142 := (Rep.reidx (Rep.reidx (Rep.reidx q72 q79) q84) q87 :); have q150 := (fun (q143 : ShelfModel.Stage) => have q148 := (fun (q144 : ShelfModel.Sample → Inv.Scale)
        (q145 : Rep q143 q86 q144) => have q146 := (Transfer.Prog.models_push _ (fun ρ => Inv.Scale) (fixed Inv.Scale) _ q86 _ q144 (@Transfer.Prog.models_empty q143) q145 :); have q147 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        ρ.2.L) _ q21 _ q146 (@Transfer.tr_std q143 Type ℝ) :); (Transfer.doneBase q143 _ q147 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q143 Type Inv.Scale) q148 :) :); have q151 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q150) _ q98 :); have q154 := (Transfer.tr_eq _ _ _ _ _ _ q151 (Rep.reidx q153 q87) :); have q155 := (Transfer.tr_and _ _ _ _ (Transfer.tr_eq _ _ _ _ _ _ q141 q142) q154 :);
        have q156 := (Transfer.tr_and _ _ _ _ (Transfer.tr_eq _ _ _ _ _ _ q119 q121) (Transfer.tr_and _ _ _ _ q132 q155) :); (Transfer.tr_and _ _ _ _ (Transfer.tr_eq _ _ _ _ _ _ q99 q100) (Transfer.tr_and _ _ _ _ q110 q156) :) :);
        have q159 := (@Transfer.tr_ex q84.stage (fixed Inv.Scale) (fun i => Inv.Scale) (fun I => Transfer.Prog.read ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => ρ.2.J) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale)
        (fixed Inv.Scale) Transfer.Prog.empty I) (fixed ℕ) (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first (fixed Inv.Scale) I) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => ρ.2.J)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) (fixed ℕ)) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ =>
        ρ.2.J) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) (fixed ℕ)) (fixed Inv.Scale) I Inv.Scale (Transfer.tr_std Type Inv.Scale) fun y h => Transfer.doneBase j (Transfer.Prog.Fits
        ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => ρ.2.J) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) (fixed ℕ)) (Transfer.Prog.fits ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ)
        (fun ρ => ρ.2.J) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) (fixed ℕ) (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Inv.Scale)
        (fixed Inv.Scale) Transfer.Prog.empty I (fun i => PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type ℕ))) = J ∧ Transfer.Prog.read ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => ρ.2.l)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) (fixed ℕ) (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first (fixed Inv.Scale) I) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Inv.Scale)
        (fun ρ => ℕ) (fun ρ => ρ.2.l) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) (fixed ℕ)) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits
        ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => ρ.2.l) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) (fixed ℕ)) (fixed Inv.Scale) I Inv.Scale (Transfer.tr_std Type Inv.Scale)
        fun y h => Transfer.doneBase j (Transfer.Prog.Fits ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => ρ.2.l) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) (fixed ℕ))
        (Transfer.Prog.fits ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => ρ.2.l) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) (fixed ℕ) (fun i => ⟨PUnit.unit, y i⟩)
        (Transfer.Prog.models_push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I (fun i => PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type ℕ))) = l ∧ Transfer.Prog.read
        ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => ρ.2.G) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) (fixed ℕ) (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first
        (fixed Inv.Scale) I) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => ρ.2.G) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) (fixed ℕ)) fun j =>
        Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => ρ.2.G) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) (fixed ℕ))
        (fixed Inv.Scale) I Inv.Scale (Transfer.tr_std Type Inv.Scale) fun y h => Transfer.doneBase j (Transfer.Prog.Fits ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => ρ.2.G) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale)
        (fixed Inv.Scale) Transfer.Prog.empty I) (fixed ℕ)) (Transfer.Prog.fits ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => ρ.2.G) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I)
        (fixed ℕ) (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I (fun i => PUnit.unit) y Transfer.Prog.models_empty h)
        (Transfer.tr_std Type ℕ))) = G ∧ Transfer.Prog.read ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => ρ.2.M) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) (fixed ℕ)
        (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first (fixed Inv.Scale) I) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => ρ.2.M) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale)
        (fixed Inv.Scale) Transfer.Prog.empty I) (fixed ℕ)) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => ρ.2.M) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) (fixed ℕ)) (fixed Inv.Scale) I Inv.Scale (Transfer.tr_std Type Inv.Scale) fun y h => Transfer.doneBase j (Transfer.Prog.Fits ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ =>
        ρ.2.M) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) (fixed ℕ)) (Transfer.Prog.fits ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℕ) (fun ρ => ρ.2.M) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) (fixed ℕ) (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I (fun i =>
        PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type ℕ))) = M ∧ Transfer.Prog.read ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℝ) (fun ρ => ρ.2.B) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale)
        (fixed Inv.Scale) Transfer.Prog.empty I) q21 (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first (fixed Inv.Scale) I) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℝ) (fun ρ => ρ.2.B)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) q21) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℝ) (fun ρ => ρ.2.B)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) q21) (fixed Inv.Scale) I Inv.Scale (Transfer.tr_std Type Inv.Scale) fun y h => Transfer.doneBase j (Transfer.Prog.Fits
        ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℝ) (fun ρ => ρ.2.B) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) q21) (Transfer.Prog.fits ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℝ) (fun ρ =>
        ρ.2.B) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) q21 (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I
        (fun i => PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type ℝ))) = B ∧ Transfer.Prog.read ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℝ) (fun ρ => ρ.2.L) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale)
        (fixed Inv.Scale) Transfer.Prog.empty I) q21 (Transfer.doneClose (Transfer.charge ShelfModel.Stage.first (fixed Inv.Scale) I) (Transfer.Prog.Fits ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℝ) (fun ρ => ρ.2.L)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) q21) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℝ) (fun ρ => ρ.2.L)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) q21) (fixed Inv.Scale) I Inv.Scale (Transfer.tr_std Type Inv.Scale) fun y h => Transfer.doneBase j (Transfer.Prog.Fits
        ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℝ) (fun ρ => ρ.2.L) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) q21) (Transfer.Prog.fits ((_ : PUnit.{1}) × Inv.Scale) (fun ρ => ℝ) (fun ρ =>
        ρ.2.L) (Transfer.Prog.push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I) q21 (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Inv.Scale) (fixed Inv.Scale) Transfer.Prog.empty I
        (fun i => PUnit.unit) y Transfer.Prog.models_empty h) (Transfer.tr_std Type ℝ))) = L) (fun i I => I.J = q2 (q10.run (q17.run (q31.run (q44.run (q59.run (q69.run (q79.run (q84.run i)))))))) ∧ I.l = q12 (q17.run (q31.run (q44.run
        (q59.run (q69.run (q79.run (q84.run i))))))) ∧ I.G = q33 (q44.run (q59.run (q69.run (q79.run (q84.run i))))) ∧ I.M = q46 (q59.run (q69.run (q79.run (q84.run i)))) ∧ I.B = q71 (q79.run (q84.run i)) ∧ I.L = q19 (q31.run (q44.run
        (q59.run (q69.run (q79.run (q84.run i))))))) (@Transfer.tr_std q84.stage Type Inv.Scale) q158 :);
        have q165 : (∀ (q160 : ShelfModel.Sample), ∃ (I : Inv.Scale), I.J = q2 (q10.run (q17.run (q31.run (q44.run (q59.run (q69.run (q79.run (q84.run q160)))))))) ∧ I.l = q12 (q17.run (q31.run (q44.run (q59.run (q69.run (q79.run
          (q84.run q160))))))) ∧ I.G = q33 (q44.run (q59.run (q69.run (q79.run (q84.run q160))))) ∧ I.M = q46 (q59.run (q69.run (q79.run (q84.run q160)))) ∧ I.B = q71 (q79.run (q84.run q160)) ∧ I.L = q19 (q31.run (q44.run (q59.run (q69.run
          (q79.run (q84.run q160))))))) := (fun (q160 : ShelfModel.Sample) => let q161 := (q69.run (q79.run (q84.run q160)) :); let q162 := (q44.run (q59.run q161) :); let q163 := (q31.run q162 :); (q0 _ (q11 (q17.run q163)) _ (q18 q163) _
        (q32 q162) _ (q45 (q59.run q161)) _ (q60 q161) (q70 (q79.run (q84.run q160))) _ (q80 (q84.run q160)) (q85 q160) :) :); (Transfer.doneBase q84.stage _ (Transfer.finish _ _ q159 q165) :) :);
        (Transfer.dischargeProof _ _ _ h _ q83 q167 :) :); (Transfer.dischargeProof _ _ _ g _ q78 q168 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q69.stage Type ℝ) q169 :) :);
        (Transfer.dischargeProof _ _ _ f _ q68 q171 :) :); (Transfer.dischargeProof _ _ _ e _ q58 q172 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44.stage Type ℕ) q173 :) :);
        (Transfer.dischargeProof _ _ _ d _ q43 q175 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31.stage Type ℕ) q176 :) :); (Transfer.dischargeProof _ _ _ c _ q30 q178 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q17.stage Type ℝ) q179 :) :); (Transfer.dischargeProof _ _ _ b _ q16 q181 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type ℕ) q182 :) :); (Transfer.dischargeProof _ _ _ a _ q9 q184 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q185 :)
      exact Transfer.doneClose _ _ q187); clear a b c d e f g h; intro capture a capture b capture c capture d capture e f capture g h)
  exact ⟨⟨_,_,_,_,_,_,a,b,c,d,e,f,g,h⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Drum
end OAI.NumberTheory.EllipticRank.Casting
