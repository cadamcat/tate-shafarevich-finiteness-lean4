-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.Budget
public import OAI.NumberTheory.EllipticRank.Dense.Seam
public import OAI.Compat.Mathlib433

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
set_option synthInstance.maxSize 4096

namespace Params
variable (z : Params)

/-- Small shift that gives `tower j` when followed by a suitable digit shift. -/
def tinyNotch (j : ℕˢ) : ℕˢ :=
  2 ^ ((2 ^ j : ℕˢ) % logUnit z.n)

lemma logUnit_pos : 0 < logUnit z.n := by
  have n : (1:ℝˢ) ≤ z.n := by (set_option backward.isDefEq.respectTransparency false in
                               let q2 := z.toSettings
                               let q3 : (Hy ℝ) := hnatCast q2.n
                               have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                               let q7 : (Hy ℝ) := hnatCast q2.T
                               let q8 := q7 ^ 4
                               let q9 := Scale.v q2.sharp
                               let q10 := Tropic.Step.one q6
                               have q11 := @Iff.mp _ (¬Tropic.Cmp q6 q9 q7 q10) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q2))
                               have q13 := fun (q4 : Tropic.Good q6 false false q8) => have q12 := (@Iff.mp (Tropic.Good q6 false false q8) (Tropic.Good q6 false false q7) (Tropic.Step.pow_zero_link q6 q7 q8 3 rfl) q4 :);
                                 (Tropic.Step.cmp_z _ _ _ _ q11 q12 :)
                               let q14 := Tropic.Op.sub q6 q10 q3
                               let q15 : (Tropic.Basis q6) := { base := 21, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q3) (Tropic.fork q6 2 (fun h => q10) (Tropic.fork q6 3 (fun h => q7) fun h => q14)) }
                               have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q15 2 q10 21 rfl rfl)
                               have q17 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q9 _ q16) 3
                               have q18 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q15 3 q7 21 rfl rfl) _ _ (Tropic.spot_intro q6 q15 0 q8 21 rfl rfl) _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q8) (Tropic.Step.cmp_z _ _ _ _ q11)
                               have q19 := Tropic.Mag.negUnit q6 q15 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 3)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) q18
                               have q20 := Tropic.Mag.ofUnit q6 q15 q9 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 3)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))))) q19
                               have q21 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) (Scale.v q2.G) q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                               have q22 := Tropic.Step.cmp_link q6 q9 (Scale.v q2.G) q10 (@And.right _ _ (@And.right _ _ (@Settings.on_G q2))) (Tropic.Step.cmp_z _ _ _ _ q21)
                               have q23 := Tropic.Mag.strong _ _ q9 _ _ _ (Tropic.spot_intro q6 q15 2 q10 21 rfl rfl) _ _ (Tropic.spot_intro q6 q15 3 q7 21 rfl rfl) q11 q22
                               have q25 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q14 _ (@Tropic.spot_intro q6 q15 4 q14 21 rfl rfl) q3 _ (Tropic.spot_intro q6 q15 1 q3 21 rfl rfl) q10 _
                                 (Tropic.spot_intro q6 q15 2 q10 21 rfl rfl) (@Tropic.Op.subRow q6 q10 q3)))
                               have q34 := @Iff.mp _ (¬Tropic.Cmp q6 q9 q3 q8) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))
                               have q38 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 2)) 3) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 3)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))))))
                                 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))))) 21 rfl rfl
                               have q40 := fun (q1 : ¬1 ≤ q3) => have q29 := (fun (q27 : ¬Tropic.Good q6 true false q14) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q10 q3) (@Tropic.Step.sign_cover q6 q14 q27)) :);
                                 have q30 := (Tropic.Lin.ofGood q6 q15 true q3 false q14 (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro q6 q15 4 q14 21 rfl rfl) (Classical.byContradiction q29) :); have q33 := (fun
                                 (q24 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q3 q10) => have q26 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q15 2 q10 21 rfl rfl) q24 :); have q31 := (Tropic.Lin.plus q6 q15 true q3
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) q26 (Tropic.Pack.spot (Nat.pow 21 4)) q30 :); (Tropic.Lin.finish q6 q15 true q3 true (Tropic.Pack.spot (Nat.pow 21 1))
                                 (Tropic.spot_intro q6 q15 1 q3 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q31) 0
                                 (@Tropic.checked q6 q15 _ 21 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q3) (@And.left _ _ (@Settings.on_n q2))) :) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _
                                 (Tropic.spot_intro q6 q15 1 q3 21 rfl rfl) _ _ (Tropic.spot_intro q6 q15 2 q10 21 rfl rfl) (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.twoMark q6 q9) :);
                                 have q36 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q23 4) _ q35 :); have q37 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q17 _ q20) _ q36 :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                 (Tropic.spot_intro q6 q15 0 q8 21 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q3 21 rfl rfl) q34 q13 _ q37 q38 :); (Tropic.Mag.finish _ _ q39 :)
                               exact Classical.byContradiction q40)
  (suffices q0 : ∀ (capture : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast capture) → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
     (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) (@Nat.floor Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing) (@HDiv.hDiv Real Real Real (@instHDiv Real
     (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Nat.cast Real Real.instNatCast capture) (Real.log (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real
     (nat_lit 2) Real.instNatCast OAI.NumberTheory.RankCircuits.Square.base._proof_1))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.n
      have q22 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :); have q20 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 q4 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q6 :);
        have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q4) _ (fun i => Nat.cast (q2 i)) q5 q7 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q8 :); have q19 := (fun (q10 : Reidx q1)
        (q11 : ∀ (i : ShelfModel.Sample), @LE.le ℝ _ 1 (Nat.cast (q2 (q10.run i)))) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q10.stage)
        (@Transfer.tr_std q10.stage ℕ 0) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :);
        have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (logUnit._proof_2 q4) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (logUnit q4) _ (fun i => ⌊Nat.cast (q2 (q10.run i)) / Real.log 2⌋₊) q12 q14 :);
        have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 _ (q11 q17)) :); (Transfer.doneBase q10.stage _ q18 :) :);
        (Transfer.dischargeProof _ _ _ n _ q9 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :)
      exact Transfer.doneClose _ _ q22); clear n; intro capture n)
  apply Nat.floor_pos.mpr
  rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)),one_mul]
  exact (show Real.log 2 ≤ 1 by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]).trans n

lemma notch_pass {w} (hw : z.Width w) (wide : 2 ≤ w) (j) :
    z.Pass 1 w (z.natMat (z.tinyNotch j)) := by
  have p := z.logUnit_pos
  have b : z.logSize (z.tinyNotch j) ≤ z.logSize (base z.n) := by
    (suffices q0 : ∀ (capture : ℕ), 0 < ⌊Nat.cast capture / Real.log 2⌋₊ → ∀ (j : ℕ), Real.log (Nat.cast (Nat.cast 2 ^ (Nat.cast 2 ^ j % ⌊Nat.cast capture / Real.log 2⌋₊))) / Nat.cast capture ≤ Real.log (Nat.cast
       (Nat.cast 2 ^ ⌊Nat.cast capture / Real.log 2⌋₊)) / Nat.cast capture from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := z.n
        let q8 := logUnit q4
        let q15 : (Hy ℝ) := hnatCast (tinyNotch z j)
        let q16 : (Hy ℝ) := hnatCast q4
        have q17 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hlog q15) q16
        have q18 := @hnatCast._proof_1 ℝ Real.instNatCast (tinyNotch z j)
        have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q20 := 2 ^ j % q8
        let q31 := fixed ℝ
        let q38 := base q4
        let q39 : (Hy ℝ) := hnatCast q38
        have q40 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hlog q39) q16
        have q58 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q56 := (fun
          (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _
          (logUnit._proof_2 q4) _ q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => ⌊Nat.cast (q2 i) / Real.log 2⌋₊) q5 q7 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q9 :);
          have q55 := (fun (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), 0 < ⌊Nat.cast (q2 (q11.run i)) / Real.log 2⌋₊) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2)
          (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage ℕ (Nat.cast 2)) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage)
          (Rep.reidx q3 q11) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (logUnit._proof_2 q4) _ q24 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q4) _ q24 :);
          have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q8) _ (@Transfer.Prog.models_push _ _ _ _ _ q8 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q11.stage)
          (@Transfer.tr_std q11.stage ℕ (Nat.cast 2))) q25) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q38 _ (fun i => Nat.cast 2 ^ ⌊Nat.cast (q2 (q11.run i)) / Real.log 2⌋₊)
          (@Transfer.Prog.models_empty q11.stage) q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q38) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q39 _ (fun i =>
          Nat.cast (Nat.cast 2 ^ ⌊Nat.cast (q2 (q11.run i)) / Real.log 2⌋₊)) (@Transfer.Prog.models_empty q11.stage) q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q39) _ q44 :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (hlog q39) _ (fun i => Real.log (Nat.cast (Nat.cast 2 ^ ⌊Nat.cast (q2 (q11.run i)) / Real.log 2⌋₊))) (@Transfer.Prog.models_empty q11.stage) q45 :);
          have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q16 _ (fun i => Nat.cast (q2 (q11.run i))) q46 q35 :); have q53 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q11.stage j q13) =>
          have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 j) _ (@Transfer.Prog.models_push _ _ _ _ _ j _ q13 q21 q14) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 ^ j) _
          (fun i => Nat.cast 2 ^ q13 i) (@Transfer.Prog.models_empty q11.stage) q22 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => ⌊Nat.cast (q2 (q11.run i)) / Real.log 2⌋₊) q23 q25 :);
          have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instModHy._proof_1 ℕ Nat.instMod (2 ^ j) q8) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => Nat.cast 2 ^ q13 i % ⌊Nat.cast (q2
          (q11.run i)) / Real.log 2⌋₊) q21 q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q20) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (tinyNotch z j) _
          (fun i => Nat.cast 2 ^ (Nat.cast 2 ^ q13 i % ⌊Nat.cast (q2 (q11.run i)) / Real.log 2⌋₊)) (@Transfer.Prog.models_empty q11.stage) q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q15 _ (fun i => Nat.cast
          (Nat.cast 2 ^ (Nat.cast 2 ^ q13 i % ⌊Nat.cast (q2 (q11.run i)) / Real.log 2⌋₊))) (@Transfer.Prog.models_empty q11.stage) (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q30) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
          (hlog._proof_1 q15) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (hlog q15) _ (fun i => Real.log (Nat.cast (Nat.cast 2 ^ (Nat.cast 2 ^ q13 i % ⌊Nat.cast (q2 (q11.run i)) / Real.log 2⌋₊))))
          (@Transfer.Prog.models_empty q11.stage) q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q16 _ (fun i => Nat.cast (q2 (q11.run i))) q34 q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _
          (logSize z (tinyNotch z j)) _ (fun i => Real.log (Nat.cast (Nat.cast 2 ^ (Nat.cast 2 ^ q13 i % ⌊Nat.cast (q2 (q11.run i)) / Real.log 2⌋₊))) / Nat.cast (q2 (q11.run i))) (@Transfer.Prog.models_empty q11.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q36) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (logSize z q38) _ (fun i => Real.log (Nat.cast (Nat.cast 2 ^ ⌊Nat.cast (q2 (q11.run i)) / Real.log 2⌋₊)) / Nat.cast (q2
          (q11.run i))) q37 (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q47) :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q48 :); have q51 := (fun (q50 : ShelfModel.Sample) => q0 _ (q12 q50) (q13 q50) :);
          (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q49 q51) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type ℕ) q53 :) :); (Transfer.dischargeProof _ _ _ p _ q10 q55 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q56 :)
        exact Transfer.doneClose _ _ q58); clear j p; intro capture p j)
    push_cast
    gcongr
    · norm_num
    exact (Nat.mod_lt _ p).le
  exact z.pass_nat (by (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                        let q4 := Tropic.Step.one q3
                        let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                        have q9 := fun (q7 : ¬Tropic.Good q3 true false q4) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q7)
                        have q12 := @Iff.mp _ (¬Tropic.Cmp q3 (Tropic.Step.two q3) (Scale.v z.G) q4) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                        have q13 := Tropic.Step.cmp_link q3 (Scale.v z.sharp) (Scale.v z.G) q4 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q12)
                        have q15 := fun (q1 : ¬Width z 1) => have q11 := (fun (q6 : Tropic.Cmp q3 (Scale.v (d z)) q4 q4) => have q10 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Scale.Mod (d z) 1)
                          (Classical.byContradiction q9) q6 :); (q1 q10 :) :); have q14 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q11 q13 _
                          (Tropic.Mag.zero q3 q5 (Scale.v (d z))) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q14 :)
                        exact Classical.byContradiction q15)) hw (by (set_option backward.isDefEq.respectTransparency false in
                                                                      let q2 := z.toSettings
                                                                      let q3 := Scale.v q2.sharp
                                                                      let q4 := logSize z (tinyNotch z j)
                                                                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                      let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                      let q7 := 1 + q4 - w
                                                                      let q8 := max q7 0
                                                                      let q9 := Tropic.Step.zero q6
                                                                      let q10 := Tropic.Op.sub q6 q8 q9
                                                                      let q11 := Tropic.Step.one q6
                                                                      let q12 := base q2.n
                                                                      have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                      let q14 := Tropic.Op.sub q6 2 w
                                                                      let q15 := Tropic.Op.sub q6 (hlog (hnatCast (tinyNotch z j)) / hnatCast q2.n) (hlog (hnatCast q12) / hnatCast q2.n)
                                                                      let q16 : (Tropic.Basis q6) := { base := 31, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q10) (Tropic.fork q6 1 (fun h => q9) fun h => q8))
                                                                                                         (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q11) fun h => hlog (hnatCast (tinyNotch z j)) / hnatCast q2.n) (Tropic.fork q6 5
                                                                                                         (fun h => 1 + q4) fun h => q7))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => w) (Tropic.fork q6 8 (fun h => Tropic.Op.sub q6 q8 q7)
                                                                        fun h => logSize z q12 - 1)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => hlog (hnatCast q12) / hnatCast q2.n) fun h => 2) (Tropic.fork q6 12 (fun h => q14) fun h =>
                                                                        q15))) }
                                                                      have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 0 q10 31 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q9 31 rfl rfl) _ _
                                                                        (Tropic.spot_intro q6 q16 2 q8 31 rfl rfl) (Tropic.Op.subRow q6 q8 q9)
                                                                      have q18 := Tropic.Lin.ofZero _ _ false q8 _ (Tropic.Lin.rzNeg _ _ _ q17)
                                                                      have q19 := Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q6 q16 1 q9 31 rfl rfl) rfl
                                                                      let q21 := Tropic.Step.two q6
                                                                      have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q16 q11 _ (Tropic.spot_intro q6 q16 3 q11 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 4 _ 31 rfl rfl) _ _
                                                                        (@Tropic.spot_intro q6 q16 5 _ 31 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 q7 _ (@Tropic.spot_intro q6 q16 6 q7 31 rfl rfl) w _
                                                                        (@Tropic.spot_intro q6 q16 7 w 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 5 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ w)))
                                                                      have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzPlus q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 8 _ 31 rfl rfl) q7 _
                                                                        (@Tropic.spot_intro q6 q16 6 q7 31 rfl rfl) q8 _ (Tropic.spot_intro q6 q16 2 q8 31 rfl rfl) (@Tropic.Op.subRow q6 q8 q7)) _ (Tropic.Lin.rzNeg _ _ _ q17))
                                                                      have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 9 _ 31 rfl rfl) q11 _
                                                                        (Tropic.spot_intro q6 q16 3 q11 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 10 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ q11)) _ (@Tropic.Lin.rscale q6 q16 _ _
                                                                        (@Tropic.spot_intro q6 q16 11 _ 31 rfl rfl) q11 _ (Tropic.spot_intro q6 q16 3 q11 31 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2))) _ (@Tropic.Lin.rzPlus q6 q16 _
                                                                        (@Tropic.Lin.radd q6 q16 q14 _ (@Tropic.spot_intro q6 q16 12 q14 31 rfl rfl) w _ (@Tropic.spot_intro q6 q16 7 w 31 rfl rfl) _ _
                                                                        (@Tropic.spot_intro q6 q16 11 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ w)) _ (@Tropic.Lin.radd q6 q16 q15 _ (@Tropic.spot_intro q6 q16 13 q15 31 rfl rfl) _ _
                                                                        (@Tropic.spot_intro q6 q16 10 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 4 _ 31 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                                                                      have q26 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q25)
                                                                      have q27 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q9)
                                                                      have q28 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q16 1 q9 31 rfl rfl) q27
                                                                      have q32 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q2.bar q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                      have q33 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q11 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q32)
                                                                      have q40 := @Iff.mp _ (Tropic.Good q6 true true q14) (Tropic.Op.leSub q6 2 w) wide
                                                                      have q41 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q16 12 q14 31 rfl rfl) q40
                                                                      have q42 := @Iff.mp (q4 ≤ logSize z q12) (Tropic.Good q6 true true q15) (@Tropic.Op.leSub q6 _ _) b
                                                                      have q43 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q16 13 q15 31 rfl rfl) q42
                                                                      have q44 := Tropic.Lin.plus q6 q16 true q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) q41 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) q43
                                                                      have q61 := fun (q1 : ¬AlmostLE q3 (1 + q4) w) => have q31 := (fun (q30 : ¬Tropic.Cmp q6 q3 q11 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q30) :);
                                                                        have q34 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q33 :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                        (Tropic.spot_intro q6 q16 3 q11 31 rfl rfl) _ _ (Tropic.spot_intro q6 q16 2 q8 31 rfl rfl) (Classical.byContradiction q31) q33 (Tropic.Mag.rootMark q6 q3) :);
                                                                        have q57 := (fun (q20 : Tropic.Cmp q6 q21 q8 q10) => have q36 := (fun (q29 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q8 q7)) =>
                                                                        Tropic.Step.cmp_link _ _ _ _ q20 q34 (Tropic.Op.maxComp q6 q7 q9 q29) :); have q37 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q36) :);
                                                                        have q38 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q6 q16 8 _ 31 rfl rfl) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                        (Nat.pow 31 1)) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) q38 :); have q49 := (fun (q47 : Tropic.Good q6 true true q10) =>
                                                                        have q48 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q6 q7 q9) q47 :); (Tropic.Step.cmp_link _ _ _ _ q20 q34 q48 :) :); have q51 := (fun
                                                                        (q22 : ¬Tropic.Promo q6 true q10 (logSize z q12 - 1)) => have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))
                                                                        (@Tropic.Lin.ofNotPromo q6 q16 q10 _ _ _ (@Tropic.spot_intro q6 q16 9 _ 31 rfl rfl) q22) _ q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ _
                                                                        (Tropic.Lin.plus _ _ _ _ _ q26 _ q39) _ q45 :); (Tropic.Lin.finish q6 q16 true q10 true (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.spot_intro q6 q16 0 q10 31 rfl rfl)
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3))
                                                                        (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                        (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))))) (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 31 10)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                        (Nat.pow 31 3)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 31 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 31 4))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.plus
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 31 13)))))) q46 0 (@Tropic.checked q6 q16 _ 31 rfl rfl) q49 :) :); have q52 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q51) :);
                                                                        have q53 := (Tropic.Step.cmp_link _ q21 _ _ q52 (Tropic.Step.cmp_link _ _ _ _ q20 q34) :); have q55 := (Tropic.Mag.plus _ _ _ _ q54 _ (@Tropic.Mag.plus q6 q16 q3 _
                                                                        (@Tropic.Mag.weak q6 q16 q3 q21 q8 _ (Tropic.spot_intro q6 q16 2 q8 31 rfl rfl) q10 _ (Tropic.spot_intro q6 q16 0 q10 31 rfl rfl) q20 q34 (@Tropic.Mag.twoMark q6 q3)) _
                                                                        (@Tropic.Mag.weak q6 q16 q3 q21 q10 _ (Tropic.spot_intro q6 q16 0 q10 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 9 _ 31 rfl rfl) q52
                                                                        (Tropic.Step.cmp_link _ _ _ _ q20 q34) (@Tropic.Mag.twoMark q6 q3))) :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q16 9 _ 31 rfl rfl) _ _
                                                                        (Tropic.spot_intro q6 q16 3 q11 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@base_size z)) q53 _ q55 (@Tropic.checked q6 q16 _ 31 rfl rfl) :);
                                                                        (Tropic.Mag.finish _ _ q56 :) :); have q58 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q16 0 q10 31 rfl rfl) q57 :);
                                                                        have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 1)) q19 (Tropic.Pack.spot (Nat.pow 31 0)) q58 :);
                                                                        (Tropic.Lin.finish q6 q16 false q8 false (Tropic.Pack.spot (Nat.pow 31 2)) (@Tropic.spot_intro _ _ 2 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q59) 0 (@Tropic.checked q6 q16 _ 31 rfl rfl) q34 :)
                                                                      exact Classical.byContradiction q61))

lemma notch_decomp (j) : ∃ a : ℕˢ, Turnstile.tower j = base z.n ^ a * z.tinyNotch j := by
  refine ⟨(2^j : ℕˢ) / logUnit z.n, ?_⟩
  (suffices q0 : ∀ (j capture : ℕ), HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) j) = HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) ⌊Nat.cast capture / Real.log (OfNat.ofNat (nat_lit 2))⌋₊ ^ (HPow.hPow
     (α := ℕ) (Nat.cast (nat_lit 2)) j / ⌊Nat.cast capture / Real.log (OfNat.ofNat (nat_lit 2))⌋₊) * HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) j % ⌊Nat.cast capture / Real.log (OfNat.ofNat
     (nat_lit 2))⌋₊) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := z.n
      let q11 := base q6
      have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q13 : (NSA.Obj.El (fixed ℕ)) := 2 ^ j
      let q14 := logUnit q6
      let q15 := q13 / q14
      let q16 := q11 ^ q15
      have q17 := @instMulHy._proof_1 ℕ instMulNat q16 (tinyNotch z j)
      let q31 := q13 % q14
      have q45 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q43 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q8 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 j) _ (@Transfer.Prog.models_push q1 _ _ _ _ j _ q2 q7 q3) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 ^ j) _ (fun i => Nat.cast 2 ^ q2 i) q7 q8 :);
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (2 ^ j)) _ q9 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 j) _
        (@Transfer.Prog.models_push q1 _ _ _ _ j _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2))) q3) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ q13 _ (fun i => Nat.cast 2 ^ q2 i) (@Transfer.Prog.models_empty q1) q24 :); have q41 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 q6 q4) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q6 _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (logUnit._proof_2 q6) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => ⌊Nat.cast
        (q4 i) / Real.log 2⌋₊) q18 q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q14) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i =>
        Nat.cast 2 ^ ⌊Nat.cast (q4 i) / Real.log 2⌋₊) (@Transfer.Prog.models_empty q1) q22 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => ⌊Nat.cast (q4 i) / Real.log 2⌋₊) q25 q20 :);
        have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instDivHy._proof_1 ℕ Nat.instDiv q13 q14) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15 _ (fun i => Nat.cast 2 ^ q2 i / ⌊Nat.cast
        (q4 i) / Real.log 2⌋₊) q23 q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow q11 q15) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16 _ (fun i =>
        (Nat.cast 2 ^ ⌊Nat.cast (q4 i) / Real.log 2⌋₊) ^ (Nat.cast 2 ^ q2 i / ⌊Nat.cast (q4 i) / Real.log 2⌋₊)) (@Transfer.Prog.models_empty q1) q29 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instModHy._proof_1 ℕ Nat.instMod q13 q14) _ q26 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q31 _ (fun i => Nat.cast 2 ^ q2 i % ⌊Nat.cast (q4 i) / Real.log 2⌋₊) q32 q33 :);
        have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q31) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (tinyNotch z j) _ (fun i =>
        Nat.cast 2 ^ (Nat.cast 2 ^ q2 i % ⌊Nat.cast (q4 i) / Real.log 2⌋₊)) q30 q35 :); have q37 := (Transfer.tr_eq _ _ (Turnstile.tower j) _ _ _ q10 (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q36) :); have q39 := (fun
        (q38 : ShelfModel.Sample) => q0 (q2 q38) (q4 q38) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q37 q39) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q41 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q43 :)
      exact Transfer.doneClose _ _ q45); clear j; intro j capture); push_cast; rw [← pow_mul,← pow_add,Nat.div_add_mod]

end Params

namespace Params
variable (z : Params)

/-- Generous integer width used in guards and probes. -/
def ports : ℕˢ := Transfer.Prog.read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℕ) (fun ρ => ⌈(delta% ρ.2) ^ 2⌉₊ + 2) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (loft z)) (fixed ℕ) (by
                      (set_option backward.isDefEq.respectTransparency false in
                       have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (loft z) q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (loft z) _ q2
                         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) ((fun ρ => ⌈ρ.2 ^ 2⌉₊ + 2 : ((_ : PUnit.{1}) × ℝ → ℕ)) :) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :);
                         (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q6 :)
                       exact Transfer.doneClose _ _ q8))

lemma ports_bounds :
    z.loft^2 + 2 ≤ z.ports ∧ (z.ports : ℝˢ) ≤ z.loft^2 + 1 + 2 := by
  (suffices q0 : ∀ (capture : ℝ), capture ^ OfNat.ofNat (nat_lit 2) + Nat.cast (nat_lit 2) ≤ Nat.cast (⌈capture ^ OfNat.ofNat (nat_lit 2)⌉₊ + OfNat.ofNat (nat_lit 2)) ∧ Nat.cast (⌈capture ^ OfNat.ofNat (nat_lit 2)⌉₊ + OfNat.ofNat
     (nat_lit 2)) ≤ capture ^ OfNat.ofNat (nat_lit 2) + OfNat.ofNat (nat_lit 1) + Nat.cast (nat_lit 2) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      let q5 := loft z ^ 2
      have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q7 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (loft z)
      have q20 := fun (q13 : ShelfModel.Stage) => have q18 := (fun (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q13 (loft z) q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (loft z) _ q14
        (@Transfer.Prog.models_empty q13) q15 :); have q17 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ⌈ρ.2 ^ 2⌉₊ + 2) _ (fixed ℕ) _ q16 (@Transfer.tr_std q13 Type ℕ) :); (Transfer.doneBase q13 _ q17 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type ℝ) q18 :)
      let q26 := q5 + 1
      have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (loft z) q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (loft z) _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q5 _ (fun i => q2 i ^ 2) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q8) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 2 _
        (fun i => Nat.cast 2) q9 (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q5 2) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
        (q5 + 2) _ (fun i => q2 i ^ 2 + Nat.cast 2) (@Transfer.Prog.models_empty q1) q11 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q20) _ q8 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (ports z) _ (fun i => ⌈q2 i ^ 2⌉₊ + 2) (@Transfer.Prog.models_empty q1) q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (ports z)) _ q22 :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast (ports z)) _ (fun i => Nat.cast (⌈q2 i ^ 2⌉₊ + 2)) q12 q23 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q24 :);
        have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q5 1) _ (@Transfer.Prog.models_push q1 _ _ q4 _ _ _ _ q9 (@Transfer.tr_std q1 ℝ _)) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ q26 _ (fun i => q2 i ^ 2 + 1) (@Transfer.Prog.models_empty q1) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 2 _ (fun i => Nat.cast 2) q28 (@Transfer.tr_std q1 ℝ (Nat.cast 2)) :);
        have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q26 2) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast (ports z)) _ (fun i => Nat.cast (⌈q2 i ^ 2⌉₊ + 2))
        (@Transfer.Prog.models_empty q1) q23 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q26 + 2) _ (fun i => q2 i ^ 2 + 1 + Nat.cast 2) q31 q30 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q32 :); have q35 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q25 q33) (fun (q34 : ShelfModel.Sample) => q0 (q2 q34)) :); (Transfer.doneBase q1 _ q35 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q36 :)
      exact Transfer.doneClose _ _ q38); intro capture); push_cast
  exact ⟨add_le_add (Nat.le_ceil _) le_rfl,
    add_le_add (Nat.ceil_lt_add_one (sq_nonneg _)).le le_rfl⟩

abbrev Ports := HFin z.ports

instance : (no_index z.G).Small z.Ports :=
  Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                        let q2 := z.toSettings
                        let q3 : (Hy ℝ) := hnatCast (ports z)
                        have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                        let q7 := Tropic.Step.one q6
                        have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q2.bar q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                        let q9 := Scale.v q2.r
                        have q10 := Tropic.Step.cmp_link q6 q9 q2.bar q7 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
                        have q11 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (basic z)) (loft z) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@loft_gaps z)))
                        let q12 := loft z ^ 2
                        let q13 := Scale.v (bigger z)
                        let q14 := Scale.v q2.h
                        let q15 := Scale.v q2.G
                        have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q17 := Tropic.Op.sub q6 q3 (q12 + 1 + 2)
                        let q18 : (Tropic.Basis q6) := { base := 19, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => loft z) fun h => q12))
                                                           (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 (loft z)) fun h => q13) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q13) fun h => q2.bar))) (Tropic.fork q6 11
                          (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q14) fun h => Tropic.Step.cost q6 q14) (Tropic.fork q6 10 (fun h => q15) fun h => Tropic.Step.cost q6 q15)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => 2) fun h =>
                          q12 + 1) (Tropic.fork q6 14 (fun h => q12 + 1 + 2) fun h => q17))) }
                        have q19 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q18 2 (loft z) 19 rfl rfl) _ _ (Tropic.spot_intro q6 q18 3 q12 19 rfl rfl) _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q12) (Tropic.Step.cmp_z _ _ _ _ q11)
                        let q20 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q15 (loft z)) q13) q9) q14
                        have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 19 rfl rfl))) _ (Tropic.Mag.ofUnit _ _ q20 _ q19)
                        have q22 := Tropic.spot_intro q6 q18 4 (Tropic.Step.cost q6 (loft z)) 19 rfl rfl
                        have q23 := Tropic.Mag.leftMark q6 q20 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q15 (loft z)) q13) q9) q14 (Tropic.Mag.rootMark q6 q20)
                        have q24 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q23)
                        have q25 := Tropic.Mag.marked q6 q18 q20 (loft z) (Tropic.Pack.spot (Nat.pow 19 4)) q22 (Tropic.Mag.rightMark _ _ _ _ q24)
                        let q27 := Tropic.Step.two q6
                        have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.rscale q6 q18 _ _ (@Tropic.spot_intro q6 q18 12 _ 19 rfl rfl) q7 _ (@Tropic.spot_intro q6 q18 0 q7 19 rfl rfl) 1 2
                          (@Tropic.Op.castRow q6 2))) _ (@Tropic.Lin.radd q6 q18 q12 _ (Tropic.spot_intro q6 q18 3 q12 19 rfl rfl) q7 _ (@Tropic.spot_intro q6 q18 0 q7 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 13 _ 19 rfl rfl) rfl)
                        have q29 := Tropic.Lin.rzPlus _ _ _ q28 _ (@Tropic.Lin.rzPlus q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 13 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 12 _ 19 rfl rfl) _ _
                          (@Tropic.spot_intro q6 q18 14 _ 19 rfl rfl) rfl) _ (@Tropic.Lin.radd q6 q18 q17 _ (@Tropic.spot_intro q6 q18 15 q17 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 14 _ 19 rfl rfl) q3 _
                          (Tropic.spot_intro q6 q18 1 q3 19 rfl rfl) (@Tropic.Op.subRow q6 q3 _)))
                        have q32 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) 19 rfl rfl
                        have q39 := @Iff.mp _ (Tropic.Good q6 true true q17) (@Tropic.Op.leSub q6 q3 _) (@And.right _ _ (@ports_bounds z))
                        have q40 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q18 15 q17 19 rfl rfl) q39
                        have q50 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 19 4))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) 2) (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))))) 19 rfl rfl
                        have q52 := @Iff.mp _ (¬Tropic.Cmp q6 (loft z) q13 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@loft_gaps z)))
                        have q53 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q18 0 q7 19 rfl rfl)
                        have q54 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q18 6 _ 19 rfl rfl) (@Tropic.Mag.rightMark q6 q20 _ q13 (Tropic.Mag.leftMark _ _ _ _ q23))
                        have q55 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (basic z)) q13 q7) (@Iff.refl _) (@And.left _ _ (@gaps_bigger z))
                        have q56 := Tropic.spot_intro q6 q18 6 (Tropic.Step.cost q6 q13) 19 rfl rfl
                        have q57 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q6 q18 5 q13 19 rfl rfl) _ _ q56 (Tropic.Step.cost_lb q6 q13) (Tropic.Step.cmp_z _ _ _ _ q55) (Tropic.Mag.twoMark q6 q20)
                        have q58 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q53) _ (Tropic.Mag.plus _ _ _ _ q54 _ q57)
                        have q59 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q18 5 q13 19 rfl rfl) q52 q10 _ q58 (@Tropic.checked q6 q18 _ 19 rfl rfl)
                        have q60 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 7 q2.bar 19 rfl rfl) _ _ (Tropic.spot_intro q6 q18 0 q7 19 rfl rfl) (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
                          (@Tropic.Mag.rightMark q6 q20 _ q9 q23)
                        have q61 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q18 7 q2.bar 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_bigger z))) q10 _ q60
                          (@Tropic.checked q6 q18 _ 19 rfl rfl)
                        have q63 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q18 9 _ 19 rfl rfl) (@Tropic.Mag.rightMark q6 q20 _ q14 (Tropic.Mag.rootMark q6 q20))
                        have q64 := @Iff.mp _ (¬Tropic.Cmp q6 q9 q14 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))
                        have q65 := Tropic.spot_intro q6 q18 9 (Tropic.Step.cost q6 q14) 19 rfl rfl
                        have q66 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q6 q18 8 q14 19 rfl rfl) _ _ q65 (Tropic.Step.cost_lb q6 q14) (Tropic.Step.cmp_z _ _ _ _ q64) (Tropic.Mag.twoMark q6 q20)
                        have q67 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q53) _ (Tropic.Mag.plus _ _ _ _ q63 _ q66)
                        have q68 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q18 8 q14 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))) q10 _ q67
                          (@Tropic.checked q6 q18 _ 19 rfl rfl)
                        have q69 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q18 11 _ 19 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q24)
                        have q70 := @Iff.mp _ (¬Tropic.Cmp q6 q14 q15 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))
                        have q71 := Tropic.spot_intro q6 q18 11 (Tropic.Step.cost q6 q15) 19 rfl rfl
                        have q72 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q6 q18 10 q15 19 rfl rfl) _ _ q71 (Tropic.Step.cost_lb q6 q15) (Tropic.Step.cmp_z _ _ _ _ q70) (Tropic.Mag.twoMark q6 q20)
                        have q73 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q53) _ (Tropic.Mag.plus _ _ _ _ q69 _ q72)
                        have q74 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q18 10 q15 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))) q10 _ q73
                          (@Tropic.checked q6 q18 _ 19 rfl rfl)
                        have q76 := fun (q1 : ¬Scale.Mod q2.G q3) => have q34 := (fun (q30 : Tropic.Cmp q6 q27 q3 q7) => have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q3 19 rfl rfl) _ _
                          (Tropic.spot_intro q6 q18 0 q7 19 rfl rfl) q30 (Tropic.Step.cmp_z q6 q15 q3 q7 q1) (Tropic.Mag.twoMark q6 q15) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q7 19 rfl rfl) _ _
                          (Tropic.spot_intro q6 q18 1 q3 19 rfl rfl) q1 q10 _ q31 q32 :); (Tropic.Mag.finish _ _ q33 :) :); have q35 := (Tropic.Lin.ofSmall q6 q18 true q3 true q7 (Tropic.Pack.spot (Nat.pow 19 0))
                          (Tropic.spot_intro q6 q18 0 q7 19 rfl rfl) q34 :); have q36 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q35 3 :); have q37 := (Tropic.Lin.plus _ _ _ _ _
                          (Tropic.Lin.ofZero _ _ true q3 _ q29) _ q36 :); have q44 := (fun (q42 : Tropic.Good q6 true true q3) => have q43 := (Tropic.Step.sign_zero q6 q3 (trop_hnatCast (ports z)) q42 :);
                          (Tropic.Step.cmp_z q6 q15 q3 q7 q1 q43 :) :); have q46 := (fun (q26 : ¬Tropic.Cmp q6 q27 q3 q12) => have q38 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 3 q12 19 rfl rfl) q26 :);
                          have q41 := (Tropic.Lin.plus q6 q18 true q3 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) q40 :); (Tropic.Lin.finish q6 q18 true q3 true
                          (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q6 q18 1 q3 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                          (Tropic.Pack.spot (Nat.pow 19 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot
                          (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 12)))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 19 1)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 19 15))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q41) 0 (@Tropic.checked q6 q18 _ 19 rfl rfl) q44 :) :); have q47 := (Tropic.Mag.weak q6 q18 q20 q27 q3 (Tropic.Pack.spot (Nat.pow 19 1))
                          (Tropic.spot_intro q6 q18 1 q3 19 rfl rfl) q12 (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q6 q18 3 q12 19 rfl rfl) (Classical.byContradiction q46) (Tropic.Step.cmp_z q6 q15 q3 q7 q1)
                          (Tropic.Mag.twoMark q6 q20) :); have q48 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q18 q20 _ (@Tropic.Mag.weak q6 q18 q20 _ _ _ (Tropic.spot_intro q6 q18 2 (loft z) 19 rfl rfl) _ _ q22
                          (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.twoMark q6 q20)) 2) _ q47 :); have q49 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q25 2) _ q48 :);
                          have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q3 19 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q21 _ q49) q50 :);
                          have q62 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q51 q59) q61 :); have q75 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q62 q68) q74 :); (Tropic.Mag.finish _ _ q75 :)
                        exact Classical.byContradiction q76))

lemma ports_width (r : z.roomy = true) : z.Width z.ports := by
  unfold Width; rw [z.d_roomy r]; (set_option backward.isDefEq.respectTransparency false in
                                   let q2 : (Hy ℝ) := hnatCast (ports z)
                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                   let q6 := Scale.v (bigger z)
                                   let q7 := Tropic.Step.one q5
                                   let q10 := Tropic.Step.two q5
                                   have q11 := @Iff.mp _ (¬Tropic.Cmp q5 q10 (Scale.v z.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                   have q12 := Tropic.Step.cmp_link q5 (Scale.v z.sharp) (Scale.v z.G) q7 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q11)
                                   let q13 := loft z
                                   have q14 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (basic z)) q13 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@loft_gaps z)))
                                   let q15 := q13 ^ 2
                                   have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   let q17 := Tropic.Op.sub q5 q2 (q15 + 1 + 2)
                                   let q18 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q2) (Tropic.fork q5 2 (fun h => q13) (Tropic.fork q5 3 (fun h => q15)
                                                                      fun h => Tropic.Step.cost q5 q13))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q6) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 q6) fun h => 2)) (Tropic.fork q5 8
                                     (fun h => q15 + 1) (Tropic.fork q5 9 (fun h => q15 + 1 + 2) fun h => q17))) }
                                   have q19 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q18 2 q13 19 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3 q15 19 rfl rfl) _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15) (Tropic.Step.cmp_z _ _ _ _ q14)
                                   let q20 := Tropic.Mag.join q5 q6 q13
                                   have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q7 19 rfl rfl))) _ (Tropic.Mag.ofUnit _ _ q20 _ q19)
                                   have q22 := Tropic.spot_intro q5 q18 4 (Tropic.Step.cost q5 q13) 19 rfl rfl
                                   have q23 := Tropic.Mag.rightMark q5 q20 q6 q13 (Tropic.Mag.rootMark q5 q20)
                                   have q24 := Tropic.Mag.marked q5 q18 q20 q13 (Tropic.Pack.spot (Nat.pow 19 4)) q22 q23
                                   have q25 := Tropic.Mag.times q5 q18 q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q24 2
                                   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q18 _ (@Tropic.Lin.rscale q5 q18 _ _ (@Tropic.spot_intro q5 q18 7 _ 19 rfl rfl) q7 _ (@Tropic.spot_intro q5 q18 0 q7 19 rfl rfl) 1 2
                                     (@Tropic.Op.castRow q5 2))) _ (@Tropic.Lin.radd q5 q18 q15 _ (Tropic.spot_intro q5 q18 3 q15 19 rfl rfl) q7 _ (@Tropic.spot_intro q5 q18 0 q7 19 rfl rfl) _ _
                                     (@Tropic.spot_intro q5 q18 8 _ 19 rfl rfl) rfl)
                                   have q28 := Tropic.Lin.rzPlus _ _ _ q27 _ (@Tropic.Lin.rzPlus q5 q18 _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 8 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 7 _ 19 rfl rfl) _ _
                                     (@Tropic.spot_intro q5 q18 9 _ 19 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q18 q17 _ (@Tropic.spot_intro q5 q18 10 q17 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 9 _ 19 rfl rfl) q2 _
                                     (Tropic.spot_intro q5 q18 1 q2 19 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
                                   have q31 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) 19 rfl rfl
                                   have q38 := @Iff.mp _ (Tropic.Good q5 true true q17) (@Tropic.Op.leSub q5 q2 _) (@And.right _ _ (@ports_bounds z))
                                   have q39 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q18 10 q17 19 rfl rfl) q38
                                   have q50 := @Iff.mp _ (¬Tropic.Cmp q5 q13 q6 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@loft_gaps z)))
                                   have q51 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q18 0 q7 19 rfl rfl)
                                   have q52 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q51) _ (@Tropic.Mag.plus q5 q18 q20 _ (@Tropic.Mag.marked q5 q18 q20 q6 _ (@Tropic.spot_intro q5 q18 6 _ 19 rfl rfl)
                                     (@Tropic.Mag.leftMark q5 q20 q6 q13 (Tropic.Mag.rootMark q5 q20))) _ (@Tropic.Mag.weak q5 q18 q20 q10 q6 _ (Tropic.spot_intro q5 q18 5 q6 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 6 _ 19 rfl rfl)
                                     (@Tropic.Step.cost_lb q5 q6) (@Tropic.Step.cmp_z q5 q13 q6 q7 q50) (Tropic.Mag.twoMark q5 q20)))
                                   have q53 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q18 5 q6 19 rfl rfl) q50 q12 _ q52 (@Tropic.checked q5 q18 _ 19 rfl rfl)
                                   have q55 := fun (q1 : ¬(0 ≤ q2 ∧ Scale.Mod (bigger z) q2)) => have q9 := (fun (q3 : Tropic.Cmp q5 q6 q2 q7) => have q8 := (@And.intro _ (Scale.Mod (bigger z) q2) (trop_hnatCast (ports z)) q3 :);
                                     (q1 q8 :) :); have q33 := (fun (q29 : Tropic.Cmp q5 q10 q2 q7) => have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q2 19 rfl rfl) _ _ (Tropic.spot_intro q5 q18 0 q7 19 rfl rfl) q29
                                     (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q5 q6) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q7 19 rfl rfl) _ _
                                     (Tropic.spot_intro q5 q18 1 q2 19 rfl rfl) q9 q12 _ q30 q31 :); (Tropic.Mag.finish _ _ q32 :) :); have q34 := (Tropic.Lin.ofSmall q5 q18 true q2 true q7 (Tropic.Pack.spot (Nat.pow 19 0))
                                     (Tropic.spot_intro q5 q18 0 q7 19 rfl rfl) q33 :); have q35 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q34 3 :); have q36 := (Tropic.Lin.plus _ _ _ _ _
                                     (Tropic.Lin.ofZero _ _ true q2 _ q28) _ q35 :); have q43 := (fun (q41 : Tropic.Good q5 true true q2) => have q42 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (ports z)) q41 :);
                                     (Tropic.Step.cmp_z _ _ _ _ q9 q42 :) :); have q45 := (fun (q26 : ¬Tropic.Cmp q5 q10 q2 q15) => have q37 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q18 3 q15 19 rfl rfl) q26 :);
                                     have q40 := (Tropic.Lin.plus q5 q18 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) q39 :); (Tropic.Lin.finish q5 q18 true q2 true
                                     (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q5 q18 1 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                     (Tropic.Pack.spot (Nat.pow 19 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot
                                     (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 7)))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 19 1)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 19 10))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q40) 0 (@Tropic.checked q5 q18 _ 19 rfl rfl) q43 :) :); have q46 := (Tropic.Mag.weak q5 q18 q20 q10 q2 (Tropic.Pack.spot (Nat.pow 19 1))
                                     (Tropic.spot_intro q5 q18 1 q2 19 rfl rfl) q15 (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q5 q18 3 q15 19 rfl rfl) (Classical.byContradiction q45) (Tropic.Step.cmp_z _ _ _ _ q9)
                                     (Tropic.Mag.twoMark q5 q20) :); have q47 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q18 q20 _ (@Tropic.Mag.weak q5 q18 q20 q10 q13 _ (Tropic.spot_intro q5 q18 2 q13 19 rfl rfl) _ _ q22
                                     (@Tropic.Step.cost_lb q5 q13) (Tropic.Step.cmp_z _ _ _ _ q14) (@Tropic.Mag.twoMark q5 q20)) 2) _ q46 :); have q48 := (Tropic.Mag.plus _ _ _ _ q21 _ (Tropic.Mag.plus _ _ _ _ q25 _ q47) :);
                                     have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q2 19 rfl rfl) q9 q12 _ q48 (@Tropic.checked q5 q18 _ 19 rfl rfl) :);
                                     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q49 q53) :)
                                   exact Classical.byContradiction q55)

end Params
namespace Marquee
variable {z : Plates true} (m : Marquee z) {s : Obs z.G} {x y : ℝˢ}

include m in
lemma stage : z.Width z.ports := z.ports_width m.roomy

variable [SectionPage z]

/-- Unpack digits. -/
def unsay := (z.parcel z.ports).inv (m.parcel_fill m.stage)

/-- Extract the `i`-th row in digit coordinates. -/
def peel (f : z.V 1 ⟶ₕ z.V z.ports) (i : z.Ports) :=
  (Hom.eval _ i).comp (m.unsay.comp f)

lemma legal_peel : Legal m.peel := by unfold peel; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → Sheets.V z.toSheets 1 ⟶ₕ Sheets.V z.toSheets ↑(Params.ports z.toParams)) (a : Plot x) =>
                                        plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (↑J_1 ⟶ᵢ ↑J)) (x_1 : NSA.Obj.El ↑J_1 → NSA.Obj.El (Params.Ports z.toParams)) (a : Plot x_1) => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                                        (Hom.legal_comp J_1) (legal_auto (Sheets.V z.toSheets 1) J_1)) (legal_auto (Πₕ (i : NSA.Obj.El (Params.Ports z.toParams)), Sheets.V z.toSheets 1) J_1)) (legal_auto (Sheets.V z.toSheets 1) J_1))
                                        (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval J_1) (legal_auto (Params.Ports z.toParams) J_1)) (plot_proof fun (i : NSA.Obj.El ↑J_1) {z : Plates true} => Params.instSmallGPorts z.toParams))
                                        (plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑J_1)) (x : NSA.Obj.El ↑J → NSA.Obj.El (Params.Ports z.toParams)) (a : Plot x) => legal_auto (Sheets.V z.toSheets 1) J)) ‹Plot x_1›)) (Plot.app
  (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_1) (legal_auto (Sheets.V z.toSheets 1) J_1)) (legal_auto (Sheets.V z.toSheets ↑(Params.ports z.toParams)) J_1)) (legal_auto (pow (Sheets.V z.toSheets 1) (HFin
  (Params.ports z.toParams))) J_1)) (legal_auto (unsay m) J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))

variable (U : (z.V 1).Sub)

/-- Success test for all rows. -/
def Cue (f : z.V 1 ⟶ₕ z.V z.ports) := ∀ i, (m.peel f i).image U ≤ U

lemma Cue.play {m : Marquee z} {U} {f} (h : m.Cue U f) :
    f.image U ≤ m.reach U z.ports := by
  rw [← m.parcel_image U m.stage,Hom.image_le_iff]
  intro a ha
  refine Hom.mem_image.mpr ⟨m.unsay (f a),?_,Hom.apply_inv ..⟩
  rw [Sub.mem_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto (Sheets.V z.toSheets 1) J) (hU := by exact fun I => plot_fun fun J r x a => legal_auto U J)]
  intro i
  have := h i (Hom.mem_image_of_mem _ ha)
  simpa [peel] using this

omit [SectionPage z] in
lemma paddle_desc (i) :
    Descends (z.V 1) (z.V z.ports) (m.grid.strut (z.paddle i)) :=
  ⟨m.grid.image_strut (z.paddle_guard i) (by (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := z.toParams
                                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                              let q5 := Tropic.Step.one q4
                                              have q6 := Tropic.spot_intro q4 ({ base := 3, env := fun h => q5 }) 0 q5 3 rfl rfl
                                              have q10 := fun (q8 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q8)
                                              let q13 := q2.toSettings
                                              have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (Scale.v q13.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                              have q15 := Tropic.Step.cmp_link q4 (Scale.v q13.sharp) (Scale.v q13.G) q5 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q14)
                                              have q16 := Tropic.Mag.zero q4 ({ base := 3, env := fun h => q5 }) (Scale.v (Params.d q2))
                                              have q17 := Tropic.checked q4 ({ base := 3, env := fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 3 0)))) Tropic.Pack.zero) 3 rfl rfl
                                              have q19 := fun (q1 : ¬Params.Width q2 1) => have q12 := (fun (q7 : Tropic.Cmp q4 (Scale.v (Params.d q2)) q5 q5) => have q11 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Scale.Mod
                                                (Params.d q2) 1) (Classical.byContradiction q10) q7 :); (q1 q11 :) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q6 q12 q15 _ q16 q17 :); (Tropic.Mag.finish _ _ q18 :)
                                              exact Classical.byContradiction q19)) m.stage (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                 let q2 := z.toSettings
                                                                                                 let q3 := Scale.v q2.sharp
                                                                                                 let q4 : (NSA.Obj.El (fixed ℝ)) := 1 + 0 / hnatCast q2.n
                                                                                                 let q5 : (Hy ℝ) := hnatCast (Params.ports z.toParams)
                                                                                                 have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                 let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                                                 let q8 := Tropic.Step.one q7
                                                                                                 let q9 := q4 - q5
                                                                                                 let q10 := max q9 0
                                                                                                 have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                 let q12 : (Tropic.Basis q7) := { base := 25, env := Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => 0 / hnatCast q2.n)
                                                                                                                                    (Tropic.fork q7 1 (fun h => Tropic.Op.inv q7 (hnatCast q2.n)) fun h => q8)) (Tropic.fork q7 4
                                                                                                                                    (Tropic.fork q7 3 (fun h => q4) fun h => q9) (Tropic.fork q7 5 (fun h => q5) fun h =>
                                                                                                                                    Tropic.Op.sub q7 q10 q9))) (Tropic.fork q7 9 (Tropic.fork q7 7 (fun h => q10) (Tropic.fork q7 8 (fun h => 2)
                                                                                                   fun h => Params.loft z.toParams ^ 2)) (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => Params.loft z.toParams ^ 2 + 2) fun h =>
                                                                                                   Tropic.Op.sub q7 (Params.loft z.toParams ^ 2 + 2) q5) (Tropic.fork q7 12 (fun h => Tropic.Op.sub q7 q10 (Tropic.Step.zero q7)) fun h =>
                                                                                                   Tropic.Step.zero q7))) }
                                                                                                 have q13 := Tropic.spot_intro q7 q12 0 (0 / hnatCast q2.n) 25 rfl rfl
                                                                                                 have q14 := Tropic.spot_intro q7 q12 1 (Tropic.Op.inv q7 (hnatCast q2.n)) 25 rfl rfl
                                                                                                 have q15 := Tropic.Op.scaleMul _ _ _ (0 / hnatCast q2.n) _ _ (@Tropic.Op.divRow q7 _ _) (Tropic.Op.zeroRow q7)
                                                                                                 have q16 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q13 _ _ q14 _ _ q15)
                                                                                                 have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q12 q8 _ (@Tropic.spot_intro q7 q12 2 q8 25 rfl rfl) _ _ q13 q4 _
                                                                                                   (@Tropic.spot_intro q7 q12 3 q4 25 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 q9 _
                                                                                                   (@Tropic.spot_intro q7 q12 4 q9 25 rfl rfl) q5 _ (@Tropic.spot_intro q7 q12 5 q5 25 rfl rfl) q4 _ (@Tropic.spot_intro q7 q12 3 q4 25 rfl rfl)
                                                                                                   (@Tropic.Op.subRow q7 q4 q5)))
                                                                                                 have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 9 _ 25 rfl rfl) _ _
                                                                                                   (@Tropic.spot_intro q7 q12 8 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 10 _ 25 rfl rfl) rfl)) _ (@Tropic.Lin.radd q7 q12 _ _
                                                                                                   (@Tropic.spot_intro q7 q12 11 _ 25 rfl rfl) q5 _ (@Tropic.spot_intro q7 q12 5 q5 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 10 _ 25 rfl rfl)
                                                                                                   (@Tropic.Op.subRow q7 _ q5))
                                                                                                 have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q12 _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 6 _ 25 rfl rfl) q9 _
                                                                                                   (@Tropic.spot_intro q7 q12 4 q9 25 rfl rfl) q10 _ (@Tropic.spot_intro q7 q12 7 q10 25 rfl rfl) (@Tropic.Op.subRow q7 q10 q9)) _
                                                                                                   (@Tropic.Lin.rscale q7 q12 _ _ (@Tropic.spot_intro q7 q12 8 _ 25 rfl rfl) q8 _ (@Tropic.spot_intro q7 q12 2 q8 25 rfl rfl) 1 2
                                                                                                   (@Tropic.Op.castRow q7 2))) _ q18
                                                                                                 have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17) _ q19
                                                                                                 have q22 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 _ _
                                                                                                   (@Tropic.spot_intro q7 q12 12 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 13 _ 25 rfl rfl) q10 _ (Tropic.spot_intro q7 q12 7 q10 25 rfl rfl)
                                                                                                   (@Tropic.Op.subRow q7 q10 _)))
                                                                                                 have q23 := Tropic.spot_intro q7 q12 13 (Tropic.Step.zero q7) 25 rfl rfl
                                                                                                 have q24 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q7)
                                                                                                 have q25 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q23 (Tropic.Step.of_zero _ _ false q24)
                                                                                                 have q26 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q7 q12 12 _ 25 rfl rfl) (Tropic.Op.maxY q7 q9 (Tropic.Step.zero q7))
                                                                                                 have q27 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 13)) q25 (Tropic.Pack.spot (Nat.pow 25 12)) q26
                                                                                                 have q29 := fun (q21 : ¬Tropic.Good q7 true false q10) => Tropic.Lin.finish q7 q12 true q10 false (Tropic.Pack.spot (Nat.pow 25 7))
                                                                                                   (Tropic.spot_intro q7 q12 7 q10 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                   (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12)))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q27) 0
                                                                                                   (@Tropic.checked q7 q12 _ 25 rfl rfl) q21
                                                                                                 have q30 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q7 q12 7 q10 25 rfl rfl) (Classical.byContradiction q29)
                                                                                                 have q31 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q20) (Tropic.Pack.spot (Nat.pow 25 7)) q30
                                                                                                 have q33 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q23 (Tropic.Step.of_zero _ _ true q24)
                                                                                                 have q34 := Tropic.spot_intro q7 q12 12 (Tropic.Op.sub q7 q10 (Tropic.Step.zero q7)) 25 rfl rfl
                                                                                                 let q42 := q2.bar
                                                                                                 have q43 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q42 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                                 have q44 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q42 q8 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q43)
                                                                                                 have q52 := Tropic.spot_intro q7 q12 11 (Tropic.Op.sub q7 (Params.loft z.toParams ^ 2 + 2) q5) 25 rfl rfl
                                                                                                 have q53 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Params.loft z.toParams ^ 2 + 2) q5)) (@Tropic.Op.leSub q7 _ q5)
                                                                                                   (@And.left _ _ (@Params.ports_bounds _))
                                                                                                 have q54 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q7 q12 9 _ 25 rfl rfl) (@Tropic.Step.pow_even q7 _ _ 1 rfl)
                                                                                                 have q55 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 9)) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))
                                                                                                   (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q52 q53)
                                                                                                 have q58 := fun (q1 : ¬AlmostLE q3 q4 q5) => have q41 := (fun (q40 : ¬Tropic.Cmp q7 q3 q8 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q40) :);
                                                                                                   have q47 := (fun (q39 : Tropic.Good q7 true true q10) => have q45 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q29) q39 :);
                                                                                                   (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q44 q45 :) :); have q49 := (fun (q32 : ¬Tropic.Good q7 false false
                                                                                                   (Tropic.Op.sub q7 q10 q9)) => have q35 := (Tropic.Op.maxComp q7 q9 (Tropic.Step.zero q7) q32 :); have q36 := (Tropic.Step.of_zero _
                                                                                                   (Tropic.Op.sub q7 q10 (Tropic.Step.zero q7)) true q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                   (Nat.pow 25 13))) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q34 q36) :);
                                                                                                   have q38 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q12 _ q10 _ (@Tropic.Lin.radd q7 q12 _ _
                                                                                                   (@Tropic.spot_intro q7 q12 12 _ 25 rfl rfl) _ _ q23 q10 _ (Tropic.spot_intro q7 q12 7 q10 25 rfl rfl)
                                                                                                   (@Tropic.Op.subRow q7 q10 _))) _ q37 :); (Tropic.Lin.finish q7 q12 true q10 true (Tropic.Pack.spot (Nat.pow 25 7))
                                                                                                   (Tropic.spot_intro q7 q12 7 q10 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12))
                                                                                                   (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))))) q38 0
                                                                                                   (@Tropic.checked q7 q12 _ 25 rfl rfl) q47 :) :); have q50 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q49) :);
                                                                                                   have q51 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q7 q12 6 _ 25 rfl rfl) q50 :); have q56 := (Tropic.Lin.plus _ _ _ _
                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) q51 _ q55 :);
                                                                                                   (Tropic.Lin.finish q7 q12 true q8 true (Tropic.Pack.spot (Nat.pow 25 2)) (@Tropic.spot_intro _ _ 2 _ 25 rfl rfl) (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                      (Nat.pow 25 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 1)) 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 25 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot
                                                                                                      (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 25 7)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                      (Tropic.Pack.spot (Nat.pow 25 2)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                      (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 25 10))))))) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))))
                                                                                                      (Tropic.Lin.plus _ _ _ _ _ q31 _ q56) 0 (@Tropic.checked q7 q12 _ 25 rfl rfl) (Tropic.Step.pos_one q7) :)
                                                                                                 exact Classical.byContradiction q58)),m.grid.den_img _⟩

/-- Action of a paddle matrix (partial permutation). -/
def ad (i) := (m.paddle_desc i).hom
omit [SectionPage z] in
lemma legal_ad : Legal m.ad := by unfold ad; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J) (legal_auto (Sheets.V z.toSheets 1) J)) (legal_auto
                                    (Sheets.V z.toSheets ↑(Params.ports z.toParams)) J)) (Plot.app (m.grid.legal_strut J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × Fin (Nat.log 2 (Nat.card
                                    (ρ.1.2 × Arch ρ.2.K)) + 1) × Bool × Bool × Bool) × Layout (ρ.1.1.2 × Arch ρ.1.2.K) (Nat.log 2 (Nat.card (ρ.1.1.2 × Arch ρ.1.2.K)))) (fun ρ => Matrix (ρ.1.1.1.2 × Arch ρ.1.1.2.K)
                                    (ρ.1.1.1.2 × Arch ρ.1.1.2.K) ℤ) (fun ρ => have m := if ↑ρ.1.2.1 = Nat.log 2 (Nat.card (ρ.1.1.1.2 × Arch ρ.1.1.2.K)) then Layout.endMic ρ.2 ρ.1.2.2.1 else Layout.flipMic ρ.2
                                                                                (↑ρ.1.2.1) ρ.1.2.2.1 ρ.1.2.2.2.1; if ρ.1.2.2.2.2 = true then Matrix.transpose (Mic.mat m) else Mic.mat m) (Transfer.Prog.plot_push
                                    ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × Fin (Nat.log 2 (Nat.card (ρ.1.2 × Arch ρ.2.K)) + 1) × Bool × Bool × Bool) (fun ρ => Layout (ρ.1.1.2 × Arch ρ.1.2.K) (Nat.log 2 (Nat.card
                                    (ρ.1.1.2 × Arch ρ.1.2.K)))) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Fin (Nat.log 2 (Nat.card (ρ.1.2 × Arch ρ.2.K)) + 1) × Bool × Bool × Bool) (legal_auto
                                    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                    (GermKit.U.standard Type) Transfer.Prog.empty z.toSettings.12) z.toAmbient.1) J) ‹Plot x›) (legal_auto (Params.spot z.toParams) J))))) (plot_proof fun i => paddle_desc m (x i))

/-- Cue suffices for stability of spread, since the action commutes with digit shifts. -/
lemma echo (M) (g : z.V 1 ⟶ₕ z.V z.ports)
    (eq : ∀ a : (z.V 1).El ⊤, m.paddle.act M (m.enter 1 a) = m.enter _ (g a))
    (cue : m.Cue U g) :
    m.paddle.Stores (m.spread U) M := by
  apply m.act_stable
  intro i _
  rw [Hom.image_le_iff]
  intro a ha
  have good := cue.play (Hom.mem_image_of_mem g ha)
  rw [mem_reach] at good
  rw [Hom.comp_apply,bar,move,Hom.comp_apply, ← Hom.comp_apply, ← wheel_comm,
    Hom.comp_apply,eq]
  exact m.move_stable U i (Hom.mem_image_of_mem _ good)

lemma ad_stable (i) (cue : m.Cue U (m.ad i)) :
    m.paddle.Stores (m.spread U) (z.paddle i) :=
  m.echo U _ _ (fun a => by rw [← El.raw_inj,raw_act,raw_enter,raw_enter,ad,El.raw_hom]) cue

lemma notch_stable (j)
    (cue : m.Cue U (z.vx 1 z.ports (z.natMat (z.tinyNotch j)))) :
    (m.paddle.wheel.act (Turnstile.tower j)).image (m.spread U) ≤ m.spread U := by
  obtain ⟨a,e⟩ := z.notch_decomp j
  rw [wheel_nat,e,wheel_mul,Hom.image_comp]

  refine ((m.move a).image_mono ?_).trans (m.move_stable U a)
  exact m.echo U _ _ (fun _ =>
    (m.enter_nat (z.notch_pass m.stage (by (set_option backward.isDefEq.respectTransparency false in
                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            let q3 : (Hy ℝ) := hnatCast (Params.ports z.toParams)
                                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                            let q6 := Tropic.Op.sub q5 2 q3
                                            let q7 := Params.loft z.toParams ^ 2
                                            let q8 := q7 + 2
                                            let q9 := Tropic.Op.sub q5 q8 q3
                                            let q10 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q3) fun h => 2)) (Tropic.fork q5 3 (fun h => q7) (Tropic.fork q5 4
                                              (fun h => q8) fun h => q9)) }
                                            have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q10 3 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q10 2 2 13 rfl rfl) _ _ (Tropic.spot_intro q5 q10 4 q8 13 rfl rfl) (@Eq.refl (NSA.Obj.El
                                              (fixed ℝ)) q8)
                                            have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q10 5 q9 13 rfl rfl) _ _ (Tropic.spot_intro q5 q10 1 q3 13 rfl rfl) _ _ (Tropic.spot_intro q5 q10 4 q8 13 rfl rfl)
                                              (Tropic.Op.subRow q5 q8 q3)
                                            have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q12
                                            have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q10 0 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q10 1 q3 13 rfl rfl) _ _ (Tropic.spot_intro q5 q10 2 2 13 rfl rfl)
                                              (Tropic.Op.subRow q5 2 q3)
                                            have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q13
                                            have q16 := Tropic.Lin.ofGood _ _ true q6 false _ _ (Tropic.spot_intro q5 q10 3 q7 13 rfl rfl) (@Tropic.Step.pow_even q5 _ q7 1 rfl)
                                            have q17 := @Iff.mp _ (Tropic.Good q5 true true q9) (Tropic.Op.leSub q5 q8 q3) (@And.left _ _ (@Params.ports_bounds _))
                                            have q18 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q10 5 q9 13 rfl rfl) q17
                                            have q19 := Tropic.Lin.plus q5 q10 true q6 (Tropic.Pack.spot (Nat.pow 13 3)) q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q18
                                            have q20 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q15) _ q19
                                            have q24 := fun (q1 : ¬2 ≤ q3) => have q22 := (fun (q21 : Tropic.Good q5 true true q6) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q3) q21) :);
                                              (Tropic.Lin.finish q5 q10 true q6 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q20 0 (@Tropic.checked q5 q10 _ 13 rfl rfl) q22 :)
                                            exact Classical.byContradiction q24)) j) _).symm) cue

/-- Numeric conditions for dial guards. -/
structure Dial (k : ℕˢ) : Prop where
  span : logUnit z.n * m.W ≤ 2 ^ k
  test : Polar.Ready z.G k
  grid : Runner.Ready z.G z.depth

set_option maxHeartbeats 4000000 in
/-- Notches + paddles suffice for stability under the entire grid! -/
lemma full {k} (d : m.Dial k)
    (tinyNotch : ∀ i : HFin k, m.Cue U (z.vx 1 z.ports (z.natMat (z.tinyNotch (hval i)))))
    (ad : ∀ i, m.Cue U (m.ad i)) :
    m.Full U := by
  refine Paddle.Loaded.store_all (p:=m.paddle)
    ⟨fun i => m.ad_stable U i (ad i),?_⟩ d.grid
  refine m.paddle.wheel.stable d.test _ ?_ (N := base z.n ^ m.W)
    (by (suffices q0 : ∀ (capture capture_1 : ℕ), 0 < (Nat.cast 2 ^ ⌊Nat.cast capture / Real.log 2⌋₊) ^ capture_1 from (by
            set_option backward.isDefEq.respectTransparency false in
            let q4 := z.n
            let q8 := base q4
            let q9 := logUnit q4
            have q27 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q10 := (Transfer.Prog.models_push _
              (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q25 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) =>
              have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (logUnit._proof_2 q4) _ q11 :);
              have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => ⌊Nat.cast (q2 i) / Real.log 2⌋₊) q10 q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q9) _ q13 :);
              have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => Nat.cast 2 ^ ⌊Nat.cast (q2 i) / Real.log 2⌋₊) (@Transfer.Prog.models_empty q1) q14 :); have q23 := (fun (q5 : ShelfModel.Sample → ℕ)
              (q6 : Rep q1 m.W q5) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m.W _ q5 q15 q6 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow q8 m.W) _ q16 :);
              have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q8 ^ m.W) _ (fun i => (Nat.cast 2 ^ ⌊Nat.cast (q2 i) / Real.log 2⌋₊) ^ q5 i) q7 q17 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ =>
              ρ.1.2 < ρ.2) _ _ q18 :); have q21 := (fun (q20 : ShelfModel.Sample) => q0 (q2 q20) (q5 q20) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q19 q21) :) :); (Transfer.dischargeFixed _ _ _ _ _
              (@Transfer.tr_std q1 Type ℕ) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :)
            exact Transfer.doneClose _ _ q27); intro capture capture); positivity) ?_ (by rw [wheel_nat]; exact m.killed)
  · intro j hj
    obtain ⟨i,rfl⟩ : ∃ i : HFin k, hval i = j := by
      (suffices q0 : ∀ (j : ℕ) {k : ℕ}, j < k → ∃ (i : Fin k), i.val = j from (by
          set_option backward.isDefEq.respectTransparency false in
          have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2 (@Transfer.Prog.models_empty q1) q3 :);
            have q26 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 k q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :);
            have q25 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q4 (q9.run i))
            (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q21 := (fun (q13 : NSA.Obj.El (HFin k)) (q14 : Reidx q9.stage)
            (q15 : (i : ShelfModel.Sample) → Fin (q4 (q9.run (q14.run i)))) (q16 : Rep q14.stage q13 q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q4 (q9.run (q14.run i)))
            (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q5 q9) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin k) _ q13 _ q15 q17 q16 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _
            (@hval._proof_1 k q13) _ q18 :); (Transfer.tr_eq _ _ (hval q13) _ _ _ q19 (Rep.reidx (Rep.reidx q3 q9) q14) :) :); have q22 := (Transfer.tr_ex (HFin k) _ (fun i => hval i = j) (fun i i_1 => i_1.val = q2 (q9.run i)) q12 q21 :);
            have q24 := (Transfer.finish _ _ q22 (fun (q23 : ShelfModel.Sample) => q0 _ (q10 q23)) :); (Transfer.doneBase q9.stage _ q24 :) :); (Transfer.dischargeProof _ _ _ hj _ q8 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q1 Type ℕ) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q28 :)
          exact Transfer.doneClose _ _ q30); clear k d tinyNotch j hj; intro j k hj); exact ⟨⟨j,hj⟩,rfl⟩
    exact m.notch_stable U _ (tinyNotch i)
  · have h := d.span
    (suffices q0 : ∀ (capture capture_1 : ℕ) {k : ℕ}, ⌊Nat.cast capture / Real.log (OfNat.ofNat (nat_lit 2))⌋₊ * capture_1 ≤ HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) k → HPow.hPow (α := ℕ) (Nat.cast
       (nat_lit 2)) ⌊Nat.cast capture / Real.log (OfNat.ofNat (nat_lit 2))⌋₊ ^ capture_1 ≤ HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) k) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := z.n
        let q9 := logUnit q4
        have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q22 := base q4
        have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (logUnit._proof_2 q4) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => ⌊Nat.cast (q2 i) / Real.log 2⌋₊)
          (@Transfer.Prog.models_empty q1) q11 :); have q44 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 m.W q5) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m.W _ q5 q12 q6 :);
          have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q9 m.W) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q9 * m.W) _ (fun i => ⌊Nat.cast (q2 i) / Real.log 2⌋₊ * q5 i)
          (@Transfer.Prog.models_empty q1) q14 :); have q42 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 k q7) => have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 k) _
          (@Transfer.Prog.models_push q1 _ _ _ _ k _ q7 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q8) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ (2 ^ k) _ (fun i => Nat.cast 2 ^ q7 i) q15 q17 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q18 :); have q41 := (fun (q20 : Reidx q1) (q21 : ∀ (i : ShelfModel.Sample), ⌊Nat.cast (q2
          (q20.run i)) / Real.log 2⌋₊ * q5 (q20.run i) ≤ Nat.cast 2 ^ q7 (q20.run i)) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q20.stage)
          (@Transfer.tr_std q20.stage ℕ (Nat.cast 2)) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (@Rep.reidx q1 _ _ _ q2 q3 q20) :);
          have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (logUnit._proof_2 q4) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => ⌊Nat.cast (q2 (q20.run i)) / Real.log 2⌋₊) q23 q25 :);
          have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q9) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q22 _ (fun i => Nat.cast 2 ^ ⌊Nat.cast (q2
          (q20.run i)) / Real.log 2⌋₊) (@Transfer.Prog.models_empty q20.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m.W _ (fun i => q5 (q20.run i)) q28 (Rep.reidx q6 q20) :);
          have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow q22 m.W) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q22 ^ m.W) _ (fun i => (Nat.cast 2 ^ ⌊Nat.cast (q2
          (q20.run i)) / Real.log 2⌋₊) ^ q5 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q20.stage)
          (@Transfer.tr_std q20.stage ℕ (Nat.cast 2)) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 k) _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ q32 (@Rep.reidx q1 _ _ k q7 q8 q20)) :);
          have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 ^ k) _ (fun i => Nat.cast 2 ^ q7 (q20.run i)) q32 q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (2 ^ k)) _ q34 :);
          have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Turnstile.tower k) _ (fun i => Nat.cast 2 ^ Nat.cast 2 ^ q7 (q20.run i)) q31 q35 :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q36 :);
          have q39 := (fun (q38 : ShelfModel.Sample) => q0 _ _ (q21 q38) :); (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q37 q39) :) :); (Transfer.dischargeProof _ _ _ h _ q19 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 Type ℕ) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q46 :)
        exact Transfer.doneClose _ _ q48); clear k d tinyNotch h; intro capture capture k h)
    push_cast at *
    rw [← pow_mul]; gcongr

end Marquee
end OAI.NumberTheory.RankCircuits.Square
