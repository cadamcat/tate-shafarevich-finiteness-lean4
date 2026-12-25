-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Dense.Echo
public import OAI.NumberTheory.EllipticRank.Dense.Ribbon

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
set_option synthInstance.maxSize 4096

namespace Marquee
variable {z : Plates true} {s t : Slot} {x y : ℝˢ} {m : Marquee z} {U : (z.V 1).Sub}

variable [Pages z]

include m in
/-- Small scalars on slot. -/
lemma scansion (hs : z.Live s) (n : ℕˢ) (mn : z.G.Mod n) :
    z.br s (z.vert (z.natMat n)) = Hom.scalar _ (Runner.num n mn) := by
  have p := z.pass_nat hs.mu hs.mu (i:=n) (by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := z.toSettings
                                               let q3 := Scale.v q2.sharp
                                               let q4 := Params.logSize z.toParams n
                                               let q5 := Slot.mu s + q4
                                               have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                               let q9 := Tropic.Step.two q8
                                               let q10 := q5 - Slot.mu s
                                               let q11 := max q10 0
                                               let q12 := Tropic.Step.one q8
                                               let q13 := Tropic.Op.sub q8 q11 q10
                                               let q14 : (Tropic.Basis q8) := { base := 17, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q4 - 0) fun h => q12) (Tropic.fork q8 2 (fun h => q11) (Tropic.fork q8 3
                                                                                  (fun h => Slot.t s * Slot.ell s) fun h => hlog (hnatCast n) / hnatCast q2.n))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q5) fun h => q10)
                                                 (Tropic.fork q8 7 (fun h => q13) (Tropic.fork q8 8 (fun h => Tropic.Step.zero q8) fun h => Tropic.Op.sub q8 q11 (Tropic.Step.zero q8)))) }
                                               have q15 := Tropic.spot_intro q8 q14 3 (Slot.t s * Slot.ell s) 17 rfl rfl
                                               have q16 := Tropic.spot_intro q8 q14 4 (hlog (hnatCast n) / hnatCast q2.n) 17 rfl rfl
                                               have q17 := Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ (Tropic.spot_intro q8 q14 5 q5 17 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q5)
                                               have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q14 6 q10 17 rfl rfl) _ _ q15 _ _ (Tropic.spot_intro q8 q14 5 q5 17 rfl rfl) (Tropic.Op.subRow q8 q5 (Slot.t s * Slot.ell s))
                                               have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
                                               have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q14 _ (@Tropic.Lin.radd q8 q14 q13 _ (@Tropic.spot_intro q8 q14 7 q13 17 rfl rfl) q10 _
                                                 (Tropic.spot_intro q8 q14 6 q10 17 rfl rfl) q11 _ (@Tropic.spot_intro q8 q14 2 q11 17 rfl rfl) (@Tropic.Op.subRow q8 q11 q10))) _ (@Tropic.Lin.rzNeg q8 q14 _ (@Tropic.Lin.radd q8 q14 _ _
                                                 (@Tropic.spot_intro q8 q14 0 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q8 q14 8 _ 17 rfl rfl) _ _ q16 (@Tropic.Op.subRow q8 _ _)))
                                               have q21 := Tropic.Lin.ofZero _ _ false q11 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20)
                                               have q22 := Tropic.spot_intro q8 q14 8 (Tropic.Step.zero q8) 17 rfl rfl
                                               have q23 := Tropic.Lin.ofGood _ _ false q11 false _ _ q22 rfl
                                               have q24 := Tropic.Lin.plus _ _ _ _ _ q21 (Tropic.Pack.spot (Nat.pow 17 8)) q23
                                               have q28 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v (Params.d z.toParams)) q2.bar q12) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))
                                               have q29 := Tropic.Step.cmp_link q8 (Scale.v q2.r) q2.bar q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q28)
                                               have q32 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q8 q14 _ (@Tropic.Lin.radd q8 q14 _ _ (@Tropic.spot_intro q8 q14 9 _ 17 rfl rfl) _ _ q22 q11 _
                                                 (Tropic.spot_intro q8 q14 2 q11 17 rfl rfl) (@Tropic.Op.subRow q8 q11 _)))
                                               have q46 := @Iff.mp _ (¬Tropic.Cmp q8 q3 q12 (q4 - 0)) (@Iff.refl _) (Params.logSize_small _ mn)
                                               have q49 := Tropic.checked q8 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 17 2)))))) 17 rfl rfl
                                               have q51 := fun (q1 : ¬AlmostLE q3 q5 (Slot.mu s)) => have q27 := (fun (q26 : ¬Tropic.Cmp q8 q3 q12 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q30 := (Tropic.Step.cmp_link _ _ _ _
                                                 (Classical.byContradiction q27) q29 :); have q37 := (fun (q31 : ¬Tropic.Good q8 false false q13) => have q33 := (Tropic.Op.maxComp q8 q10 (Tropic.Step.zero q8) q31 :);
                                                 have q34 := (Tropic.Lin.ofGood _ _ false q11 false _ _ (@Tropic.spot_intro q8 q14 9 _ 17 rfl rfl) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 8)) q23
                                                 (Tropic.Pack.spot (Nat.pow 17 9)) q34 :); (Tropic.Lin.finish q8 q14 false q11 false (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro q8 q14 2 q11 17 rfl rfl) (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 9)))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q35) 0 (@Tropic.checked q8 q14 _ 17 rfl rfl) q30 :) :);
                                                 have q39 := (fun (q25 : Tropic.Cmp q8 q9 q11 q13) => Tropic.Step.cmp_link _ _ _ _ q25 q30 (Classical.byContradiction q37) :); have q40 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                 (Tropic.spot_intro q8 q14 7 q13 17 rfl rfl) q39 :); have q44 := (fun (q6 : ¬Tropic.Cmp q8 q9 q11 (q4 - 0)) => have q41 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                 (@Tropic.spot_intro q8 q14 0 _ 17 rfl rfl) q6 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 7)) q40 (Tropic.Pack.spot (Nat.pow 17 0)) q41 :);
                                                 (Tropic.Lin.finish q8 q14 false q11 false (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro q8 _ 2 q11 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))))
                                                 (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q42) 0
                                                 (@Tropic.checked q8 q14 _ 17 rfl rfl) q30 :) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q30 :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _
                                                 (Tropic.spot_intro q8 q14 1 q12 17 rfl rfl) _ _ (Tropic.spot_intro q8 q14 2 q11 17 rfl rfl) (Classical.byContradiction q27) q29 (Tropic.Mag.rootMark q8 q3) :);
                                                 have q48 := (Tropic.Mag.plus _ _ _ _ q47 _ (@Tropic.Mag.weak q8 q14 q3 q9 q11 _ (Tropic.spot_intro q8 q14 2 q11 17 rfl rfl) _ _ (Tropic.spot_intro q8 q14 0 (q4 - 0) 17 rfl rfl)
                                                 (Classical.byContradiction q44) q30 (@Tropic.Mag.twoMark q8 q3)) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q14 0 (q4 - 0) 17 rfl rfl) _ _
                                                 (Tropic.spot_intro q8 q14 1 q12 17 rfl rfl) q46 q45 _ q48 q49 :); (Tropic.Mag.finish _ _ q50 :)
                                               exact Classical.byContradiction q51))
  have e := z.ev_vx hs p
  rw [z.ev_self hs,Hom.comp_id,Hom.id_comp] at e
  change z.ver .. = _
  rw [← e]
  ext a
  apply m.enter_inj
  rw [m.enter_nat p, ← smul_el,Dense.map_smul,← wheel_nat]
  rw [show (n : ℤˢ) = (Runner.num n mn : ℤˢ) from rfl,m.paddle.wheel.small,smul_el]

include m in
/-- Fork from gate interpolation. -/
lemma phrase {k} (mk : z.G.Mod (Polar.samples k)) (f : z.Ribbon)
    (hs : z.Live s) (j a) (beat : z.Beat (j+1) a)
    (gate : (z.br s (f.gate j)).image (m.reach U s.mu) ≤ m.reach U s.mu)
    (calm : z.CalmReel x a) (mx : z.d.Mod x) :
    Polar.Fork mk (m.reach U s.mu) (z.br s (f.read a))
      (fun i => z.br s (f.read (z.wind j a (hval i)))) := by
  have g := f.gate_cheap j
  have l := (calm.fst j).cheap f mx
  have r := (calm.diff j).cheap f (by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := z.toSettings
                                       let q3 : (Hy ℝ) := hnatCast q2.n
                                       let q4 := x + 1 / q3
                                       have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                       let q8 : (Hy ℝ) := hnatCast q2.T
                                       let q9 := q8 ^ 4
                                       let q10 := Scale.v q2.sharp
                                       let q11 := Tropic.Step.one q7
                                       have q12 := @Iff.mp _ (¬Tropic.Cmp q7 q10 q8 q11) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q2))
                                       have q14 := fun (q5 : Tropic.Good q7 false false q9) => have q13 := (@Iff.mp (Tropic.Good q7 false false q9) (Tropic.Good q7 false false q8) (Tropic.Step.pow_zero_link q7 q8 q9 3 rfl) q5 :);
                                         (Tropic.Step.cmp_z _ _ _ _ q12 q13 :)
                                       let q15 := Tropic.Op.inv q7 q3
                                       let q16 : (Tropic.Basis q7) := { base := 27, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q3) (Tropic.fork q7 2 (fun h => q11) fun h => q15)) (Tropic.fork q7 5
                                         (Tropic.fork q7 4 (fun h => q4) fun h => q8) (Tropic.fork q7 6 (fun h => 1 / q3) fun h => x)) }
                                       have q17 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q16 2 q11 27 rfl rfl)
                                       have q18 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q17) 5
                                       have q19 := @Iff.mp _ (¬Tropic.Cmp q7 q10 q3 q9) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))
                                       have q20 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q16 1 q3 27 rfl rfl) _ _ (Tropic.spot_intro q7 q16 3 q15 27 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15) (Tropic.Step.cmp_z _ _ _ _ q19)
                                       have q21 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q20)
                                       let q22 := Scale.v q2.G
                                       have q23 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) q22 q11) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                       have q24 := Tropic.Step.cmp_link q7 q10 q22 q11 (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q23)
                                       have q27 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q16 5 q8 27 rfl rfl) _ _ (Tropic.spot_intro q7 q16 0 q9 27 rfl rfl) _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q9) (Tropic.Step.cmp_z _ _ _ _ q12)
                                       have q28 := Tropic.Mag.negUnit q7 q16 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) q27
                                       let q30 := Tropic.Step.two q7
                                       have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q7 q16 _ _ (@Tropic.spot_intro q7 q16 6 _ 27 rfl rfl) q15 _ (Tropic.spot_intro q7 q16 3 q15 27 rfl rfl) 1 1 (@Tropic.Op.scaleMul q7 q11 q15 _ 1 1
                                         (@Tropic.Op.divRow q7 q11 q3) (@Tropic.Op.oneRow q7))) _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 x _ (@Tropic.spot_intro q7 q16 7 x 27 rfl rfl) _ _
                                         (@Tropic.spot_intro q7 q16 6 _ 27 rfl rfl) q4 _ (Tropic.spot_intro q7 q16 4 q4 27 rfl rfl) rfl))
                                       have q44 := Tropic.Mag.ofUnit q7 q16 q10 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) q28
                                       have q46 := Tropic.checked q7 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 5) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 4)
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 27 2)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))))))) 27 rfl rfl
                                       have q48 := fun (q1 : ¬Scale.Mod (Params.d z.toParams) q4) => have q25 := (Tropic.Mag.strong _ _ q10 _ _ _ (Tropic.spot_intro q7 q16 2 q11 27 rfl rfl) _ _
                                         (Tropic.spot_intro q7 q16 4 q4 27 rfl rfl) q1 q24 :); have q26 := (Tropic.Mag.plus _ _ _ _ q18 _ (Tropic.Mag.plus _ _ _ _ q21 _ q25) :); have q35 := (fun (q32 : Tropic.Cmp q7 q30 q4 x) =>
                                         have q33 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q16 _ _ x _ (Tropic.spot_intro q7 q16 7 x 27 rfl rfl) q11 _ (Tropic.spot_intro q7 q16 2 q11 27 rfl rfl) mx
                                         (@Tropic.Step.cmp_link q7 q30 q4 x q32 (@Tropic.Step.cmp_z q7 _ q4 q11 q1)) (@Tropic.Mag.rootMark q7 _)) _ (@Tropic.Mag.weak q7 q16 _ q30 q4 _ (Tropic.spot_intro q7 q16 4 q4 27 rfl rfl) x _
                                         (Tropic.spot_intro q7 q16 7 x 27 rfl rfl) q32 (@Tropic.Step.cmp_z q7 _ q4 q11 q1) (@Tropic.Mag.twoMark q7 _)) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                         (Tropic.spot_intro q7 q16 2 q11 27 rfl rfl) _ _ (Tropic.spot_intro q7 q16 4 q4 27 rfl rfl) q1 q24 _ q33 (@Tropic.checked q7 q16 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q34 :) :);
                                         have q36 := (Tropic.Lin.ofSmall q7 q16 false q4 false x (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.spot_intro q7 q16 7 x 27 rfl rfl) q35 :); have q41 := (fun (q29 : ¬Tropic.Cmp q7 q30 q4 q15) =>
                                         have q37 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q16 3 q15 27 rfl rfl) q29 :); have q38 := (Tropic.Lin.plus q7 q16 false q4 (Tropic.Pack.spot (Nat.pow 27 7)) q36
                                         (Tropic.Pack.spot (Nat.pow 27 3)) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q4 _ q31) _ q38 :); (Tropic.Lin.finish q7 q16 false q4 false (Tropic.Pack.spot
                                         (Nat.pow 27 4)) (Tropic.spot_intro q7 q16 4 q4 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 6)) 1) (Tropic.Pack.swap
                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 3)) 1))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 27 4)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 3)))) q39 0 (@Tropic.checked q7 q16 _ 27 rfl rfl)
                                         (@Tropic.Step.cmp_z q7 _ q4 q11 q1) :) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 4 q4 27 rfl rfl) _ _ (Tropic.spot_intro q7 q16 3 q15 27 rfl rfl)
                                         (Classical.byContradiction q41) (@Tropic.Step.cmp_z q7 _ q4 q11 q1) (Tropic.Mag.twoMark q7 q10) :); have q43 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q16 q10 _
                                         (@Tropic.Mag.strong q7 q16 q10 q10 q11 _ (Tropic.spot_intro q7 q16 2 q11 27 rfl rfl) q8 _ (Tropic.spot_intro q7 q16 5 q8 27 rfl rfl) q12 q24) 4) _ q42 :); have q45 := (Tropic.Mag.plus _ _ _ _ q26 _
                                         (Tropic.Mag.plus _ _ _ _ q44 _ q43) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q7 q16 1 q3 27 rfl rfl) q19 q14 _ q45 q46 :);
                                         (Tropic.Mag.finish _ _ q47 :)
                                       exact Classical.byContradiction q48))

  refine ⟨z.br s (f.read (z.half₀ j a)), z.br s (f.read (z.half₁ j a)),_,gate,?_,?_⟩
  · rw [f.split j a beat,z.br_add hs l (g.mul r),z.br_mul hs g r]
  intro i
  dsimp only; rw [f.wind]
  have n := Runner.mod_val i mk
  have v : z.CheapB (z.vert (z.natMat (hval i))) :=
    (z.cheapB_vert _).mpr (by (set_option backward.isDefEq.respectTransparency false in
                               let q2 := z.toParams
                               let q3 := Params.natMat q2 (hval i)
                               have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                               let q7 := Params.price q2 q3
                               let q8 := Params.logSize q2 (hval i)
                               let q9 := q8 - 0
                               let q10 := Tropic.Step.one q6
                               let q11 := Tropic.Step.zero q6
                               let q12 := q2.toSettings
                               let q13 := hlog (hnatCast (hval i)) / hnatCast q12.n
                               let q14 := Tropic.Op.sub q6 q7 q13
                               let q15 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q9) (Tropic.fork q6 1 (fun h => q10) fun h => q7)) (Tropic.fork q6 3 (fun h => q11) (Tropic.fork q6 4 (fun h =>
                                 q13) fun h => q14)) }
                               have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q15 3 q11 11 rfl rfl) _ _ (Tropic.spot_intro q6 q15 4 q13 11 rfl rfl) (Tropic.Op.subRow q6 q13 q11)
                               have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 5 q14 11 rfl rfl) _ _ (Tropic.spot_intro q6 q15 4 q13 11 rfl rfl) _ _ (Tropic.spot_intro q6 q15 2 q7 11 rfl rfl) (Tropic.Op.subRow q6 q7 q13)
                               have q18 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
                               have q19 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)
                               have q20 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q15 3 q11 11 rfl rfl) q19
                               have q21 := Tropic.Lin.plus q6 q15 true q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) q18 (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 11 3))) q20
                               have q23 := @Iff.mp (q7 ≤ q8) (Tropic.Good q6 true true q14) (Tropic.Op.leSub q6 q7 q13) (Params.price_natMat q2 (hval i))
                               have q24 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q15 5 q14 11 rfl rfl) q23
                               let q28 := Scale.v (Params.d q2)
                               let q33 := Tropic.Step.two q6
                               let q35 := q12.bar
                               have q36 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q12.u) q35 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q12)))
                               have q37 := Tropic.Step.cmp_link q6 (Scale.v q12.r) q35 q10 (@And.right _ _ (@Settings.on_r q12)) (Tropic.Step.cmp_z _ _ _ _ q36)
                               let q38 := Scale.v q12.sharp
                               have q41 := @Iff.mp _ (¬Tropic.Cmp q6 q38 q10 q9) (@Iff.refl _) (Params.logSize_small _ n)
                               have q42 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
                               have q44 := fun (q1 : ¬Params.Cheap q2 q3) => have q29 := (fun (q26 : Tropic.Good q6 true true q7) => have q27 := (Tropic.Step.sign_zero q6 q7 (Params.price_nonneg q2 q3) q26 :);
                                 (Tropic.Step.cmp_z q6 q28 q7 q10 q1 q27 :) :); have q31 := (fun (q4 : ¬Tropic.Promo q6 true q7 q9) => have q22 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q9 11 rfl rfl) q4 :);
                                 have q25 := (Tropic.Lin.plus q6 q15 true q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q24 :); (Tropic.Lin.finish q6 q15 true q7 true
                                 (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro q6 _ 2 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                 (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4)))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q25) 0 (@Tropic.checked q6 q15 _ 11 rfl rfl) q29 :) :); have q32 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31) :);
                                 have q34 := (Tropic.Step.cmp_link _ q33 _ _ q32 (Tropic.Step.cmp_z q6 q28 q7 q10 q1) :); have q39 := (Tropic.Mag.strong q6 q15 q38 q28 q10 (Tropic.Pack.spot (Nat.pow 11 1))
                                 (Tropic.spot_intro q6 q15 1 q10 11 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q6 q15 2 q7 11 rfl rfl) q1 q37 :); have q40 := (Tropic.Mag.weak _ _ _ q33 _ _
                                 (Tropic.spot_intro q6 q15 2 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q15 0 q9 11 rfl rfl) q32 (Tropic.Step.cmp_z q6 q28 q7 q10 q1) (Tropic.Mag.twoMark q6 q38) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                 (Tropic.spot_intro q6 q15 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q10 11 rfl rfl) q41 q34 _ (Tropic.Mag.plus _ _ _ _ q39 _ q40) q42 :); (Tropic.Mag.finish _ _ q43 :)
                               exact Classical.byContradiction q44))
  constructor
  · rw [z.br_add hs l (v.mul r),z.br_mul hs v r,m.scansion hs _ n]
    rfl
  · rw [← z.br_mul hs g (l.add (v.mul r)),← z.br_mul hs (l.add (v.mul r)) g,f.gate_comm]

/-- Height budget per level. -/
def toll (x : ℝˢ) (k j : ℕˢ) := x + ((k:ℝˢ) - j) * ((k:ℝˢ)+1)⁻¹

omit [Pages z] in
lemma toll_mod (mx : z.d.Mod x) {k j : ℕˢ} (e : j ≤ k) : z.d.Mod (toll x k j) := by
  have : (j:ℝˢ) ≤ k := hnatCast_le.mpr e
  unfold toll; (set_option backward.isDefEq.respectTransparency false in
                let q2 := z.toParams
                let q3 : (Hy ℝ) := hnatCast k - hnatCast j
                let q4 : (Hy ℝ) := hnatCast k + 1
                let q5 := q3 * q4⁻¹
                let q6 := x + q5
                have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                let q9 := Tropic.Step.two q8
                let q10 := q2.toSettings
                let q11 := Tropic.Step.one q8
                have q12 := @Iff.mp _ (¬Tropic.Cmp q8 q9 (Scale.v q10.G) q11) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                have q13 := Tropic.Step.cmp_link q8 (Scale.v q10.sharp) (Scale.v q10.G) q11 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q12)
                let q16 := Tropic.Op.sub q8 (hnatCast j) (hnatCast k)
                let q17 : (Tropic.Basis q8) := { base := 15, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q11) fun h => q6) (Tropic.fork q8 2 (fun h => q4) (Tropic.fork q8 3 (fun h => q4⁻¹) fun h => q3)))
                                                   (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q5) fun h => q16) (Tropic.fork q8 7 (fun h => x) (Tropic.fork q8 8 (fun h => hnatCast j) fun h => hnatCast k))) }
                have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q17 7 x 15 rfl rfl) _ _ (Tropic.spot_intro q8 q17 5 q5 15 rfl rfl) _ _ (Tropic.spot_intro q8 q17 1 q6 15 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q6)
                have q19 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q18)
                have q29 := Tropic.Step.inv_good q8 q4 (q4⁻¹) rfl false false
                let q34 := Scale.v (Params.d q2)
                have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q17 _ (@Tropic.Lin.radd q8 q17 q3 _ (Tropic.spot_intro q8 q17 4 q3 15 rfl rfl) _ _ (@Tropic.spot_intro q8 q17 8 _ 15 rfl rfl) _ _
                  (@Tropic.spot_intro q8 q17 9 _ 15 rfl rfl) (@Tropic.Op.subRow q8 _ _))) _ (@Tropic.Lin.rzNeg q8 q17 _ (@Tropic.Lin.radd q8 q17 q16 _ (Tropic.spot_intro q8 q17 6 q16 15 rfl rfl) _ _
                  (@Tropic.spot_intro q8 q17 9 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q8 q17 8 _ 15 rfl rfl) (@Tropic.Op.subRow q8 _ _)))
                have q52 := Tropic.spot_intro q8 q17 9 (hnatCast k) 15 rfl rfl
                have q53 := Tropic.spot_intro q8 q17 8 (hnatCast j) 15 rfl rfl
                have q54 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q17 6 q16 15 rfl rfl) _ _ q52 _ _ q53 (Tropic.Op.subRow q8 (hnatCast j) (hnatCast k))
                have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q17 _ (@Tropic.Lin.radd q8 q17 _ _ (@Tropic.spot_intro q8 q17 9 _ 15 rfl rfl) q11 _ (Tropic.spot_intro q8 q17 0 q11 15 rfl rfl) q4 _
                  (Tropic.spot_intro q8 q17 2 q4 15 rfl rfl) rfl)) _ q54
                have q58 := fun (q56 : ¬Tropic.Good q8 true false q11) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q56)
                have q59 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q8 q17 0 q11 15 rfl rfl) (Classical.byContradiction q58)
                have q60 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q55) (Tropic.Pack.spot (Nat.pow 15 0)) q59
                have q61 := Tropic.Lin.ofGood _ _ true q16 false _ _ q53 (trop_hnatCast j)
                have q73 := Tropic.checked q8 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
                  (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 15 6)))))))) 15 rfl rfl
                have q75 := fun (q1 : ¬Scale.Mod (Params.d q2) q6) => have q23 := (fun (q20 : Tropic.Cmp q8 q9 q6 x) => have q21 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q17 _ _ x _ (Tropic.spot_intro q8 q17 7 x 15 rfl rfl) q11 _
                  (Tropic.spot_intro q8 q17 0 q11 15 rfl rfl) mx (@Tropic.Step.cmp_link q8 q9 q6 x q20 (@Tropic.Step.cmp_z q8 _ q6 q11 q1)) (@Tropic.Mag.rootMark q8 _)) _ (@Tropic.Mag.weak q8 q17 _ q9 q6 _
                  (Tropic.spot_intro q8 q17 1 q6 15 rfl rfl) x _ (Tropic.spot_intro q8 q17 7 x 15 rfl rfl) q20 (@Tropic.Step.cmp_z q8 _ q6 q11 q1) (@Tropic.Mag.twoMark q8 _)) :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _
                  (Tropic.spot_intro q8 q17 0 q11 15 rfl rfl) _ _ (Tropic.spot_intro q8 q17 1 q6 15 rfl rfl) q1 q13 _ q21 (@Tropic.checked q8 q17 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q22 :) :);
                  have q24 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q17 7 x 15 rfl rfl) q23 :); have q28 := (fun (q15 : ¬Tropic.Cmp q8 q9 q6 q5) => have q25 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                  (Tropic.spot_intro q8 q17 5 q5 15 rfl rfl) q15 :); have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 7)) q24 (Tropic.Pack.spot (Nat.pow 15 5)) q25 :); (Tropic.Lin.finish q8 q17 false q6 false
                  (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q8 _ 1 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 5)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q26) 0 (@Tropic.checked q8 q17 _ 15 rfl rfl)
                  (@Tropic.Step.cmp_z q8 _ q6 q11 q1) :) :); have q32 := (fun (q14 : Tropic.Good q8 false false q4) => have q30 := (Tropic.Step.prod_right q8 q3 (q4⁻¹) q5 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q5) (Iff.mpr q29 q14) :);
                  (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) (@Tropic.Step.cmp_z q8 _ q6 q11 q1) q30 :) :); have q33 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q17 2 q4 15 rfl rfl) _ _ (Tropic.spot_intro q8 q17 3
                  (q4⁻¹) 15 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) (q4⁻¹)) q32 :); have q35 := (Tropic.Mag.ofUnit _ _ q34 _ (Tropic.Mag.negUnit _ _ _ q33) :); have q36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28)
                  (Tropic.Step.cmp_z q8 q34 q6 q11 q1) :); have q37 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q17 4 q3 15 rfl rfl) _ _ (Tropic.spot_intro q8 q17 3 (q4⁻¹) 15 rfl rfl) _ _
                  (Tropic.spot_intro q8 q17 5 q5 15 rfl rfl) rfl q36 :); have q38 := (Tropic.Mag.ofUnit _ _ q34 _ q37 :); have q39 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _
                  (@Tropic.spot_intro q8 _ 0 q11 15 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q35 _ q38) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q17 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q8 q17 5 q5 15 rfl rfl)
                  (Classical.byContradiction q28) (Tropic.Step.cmp_z q8 q34 q6 q11 q1) (Tropic.Mag.twoMark q8 q34) :); have q47 := (fun (q45 : Tropic.Good q8 false false q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28)
                  (Tropic.Step.cmp_z q8 q34 q6 q11 q1) (Tropic.Step.prod_left q8 q3 (q4⁻¹) q5 rfl q45) :); have q49 := (fun (q41 : ¬Tropic.Cmp q8 q9 q3 q16) => have q43 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                  (Tropic.spot_intro q8 q17 6 q16 15 rfl rfl) q41 :); have q44 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q42) (Tropic.Pack.spot (Nat.pow 15 6)) q43 :); (Tropic.Lin.finish q8 q17 false q3 true
                  (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q8 q17 4 q3 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot
                  (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Pack.spot (Nat.pow 15 6))) q44 0 (@Tropic.checked q8 q17 _ 15 rfl rfl) q47 :) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q17 4 q3 15 rfl rfl) _ _
                  (Tropic.spot_intro q8 q17 6 q16 15 rfl rfl) (Classical.byContradiction q49) q47 (Tropic.Mag.twoMark q8 q34) :); have q67 := (fun (q64 : Tropic.Good q8 true false q16) => have q65 := (Tropic.Step.sign_zero _ _ q64
                  (@Iff.mp _ _ (@Tropic.Op.leSub q8 _ _) this) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q47 q65 :) :); have q69 := (fun (q51 : ¬Tropic.Cmp q8 q9 q16 q4) =>
                  have q62 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q17 2 q4 15 rfl rfl) q51 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 8)) q61 (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 15 2))) q62 :); (Tropic.Lin.finish q8 q17 true q16 false (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q8 q17 6 q16 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q63) 0 (@Tropic.checked q8 q17 _ 15 rfl rfl) q67 :) :); have q70 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q47 :);
                  have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q17 6 q16 15 rfl rfl) _ _ (Tropic.spot_intro q8 q17 2 q4 15 rfl rfl) (Classical.byContradiction q69) q70 (Tropic.Mag.twoMark q8 q34) :);
                  have q72 := (Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.plus _ _ _ _ q50 _ q71) :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q17 0 q11 15 rfl rfl) _ _
                  (Tropic.spot_intro q8 q17 1 q6 15 rfl rfl) q1 q13 _ (Tropic.Mag.plus _ _ _ _ q39 _ q72) q73 :); (Tropic.Mag.finish _ _ q74 :)
                exact Classical.byContradiction q75)

omit [Pages z] in
lemma toll_step {i k : ℕˢ} (mi : z.G.Mod i) (mk : z.G.Mod k) (x j) :
    toll x k (j+1) + z.logSize i + 1/z.n + 1/z.n ≤ toll x k j := by
  have b : z.logSize i + 1/z.n + 1/z.n ≤ ((k:ℝˢ)+1)⁻¹ := by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Params.logSize z.toParams i
     let q3 := z.toSettings
     let q4 : (Hy ℝ) := hnatCast q3.n
     let q5 := 1 / q4
     let q6 := q2 + q5 + q5
     let q7 : (Hy ℝ) := hnatCast k + 1
     let q8 := q7⁻¹
     have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q11 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q10 }
     let q12 := q2 - 0
     let q13 := Scale.v q3.G
     let q14 := Tropic.Step.cost q11 q13
     let q15 := Tropic.Step.one q11
     let q16 := Tropic.Op.inv q11 q4
     let q17 := Tropic.Step.zero q11
     let q18 : (Hy ℝ) := hnatCast q3.T
     let q19 := q18 ^ 4
     let q20 : (Tropic.Basis q11) := { base := 29, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q14) fun h => q15) (Tropic.fork q11 2 (fun h => q13) fun h => q12)) (Tropic.fork q11 5
                                         (Tropic.fork q11 4 (fun h => q7) fun h => q8) (Tropic.fork q11 6 (fun h => hnatCast k) fun h => q5))) (Tropic.fork q11 11 (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => q16) fun h => hlog
       (hnatCast i) / q4) (Tropic.fork q11 10 (fun h => q2 + q5) fun h => q6)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => Tropic.Op.sub q11 q6 q8) fun h => q17) (Tropic.fork q11 14 (fun h => q19) (Tropic.fork q11 15 (fun h => q4)
       fun h => q18)))) }
     have q21 := Tropic.Op.scaleMul _ _ _ q5 _ _ (Tropic.Op.divRow q11 q15 q4) (Tropic.Op.oneRow q11)
     have q22 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q20 7 q5 29 rfl rfl) _ _ (Tropic.spot_intro q11 q20 8 q16 29 rfl rfl) _ _ q21
     have q23 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) 2
     have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.radd q11 q20 _ _ (@Tropic.spot_intro q11 q20 9 _ 29 rfl rfl) q5 _ (Tropic.spot_intro q11 q20 7 q5 29 rfl rfl) _ _ (@Tropic.spot_intro q11 q20 10 _ 29 rfl rfl) rfl)
     have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q20 _ (@Tropic.Lin.radd q11 q20 _ _ (@Tropic.spot_intro q11 q20 12 _ 29 rfl rfl) q8 _ (@Tropic.spot_intro q11 q20 5 q8 29 rfl rfl) q6 _
       (@Tropic.spot_intro q11 q20 11 q6 29 rfl rfl) (@Tropic.Op.subRow q11 q6 q8))) _ (@Tropic.Lin.radd q11 q20 q12 _ (@Tropic.spot_intro q11 q20 3 q12 29 rfl rfl) q17 _ (@Tropic.spot_intro q11 q20 13 q17 29 rfl rfl) _ _
       (@Tropic.spot_intro q11 q20 9 _ 29 rfl rfl) (@Tropic.Op.subRow q11 _ q17))
     have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q20 _ _ (@Tropic.spot_intro q11 q20 10 _ 29 rfl rfl) q5 _ (Tropic.spot_intro q11 q20 7 q5 29 rfl rfl) q6 _ (@Tropic.spot_intro q11 q20 11 q6 29 rfl rfl) rfl) _ q25
     have q27 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q26)
     have q28 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q17)
     have q29 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q11 q20 13 q17 29 rfl rfl) q28
     have q30 := Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) q29
     let q32 := Tropic.Step.two q11
     let q34 := Scale.v q3.sharp
     have q35 := @Iff.mp _ (¬Tropic.Cmp q11 q34 q18 q15) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q3))
     have q37 := fun (q33 : Tropic.Good q11 false false q19) => have q36 := (@Iff.mp (Tropic.Good q11 false false q19) (Tropic.Good q11 false false q18) (Tropic.Step.pow_zero_link q11 q18 q19 3 rfl) q33 :);
       (Tropic.Step.cmp_z _ _ _ _ q35 q36 :)
     have q38 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q20 1 q15 29 rfl rfl)
     have q39 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q38) 3
     have q40 := @Iff.mp _ (¬Tropic.Cmp q11 q34 q4 q19) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
     have q41 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q11 q20 15 q4 29 rfl rfl) _ _ (Tropic.spot_intro q11 q20 8 q16 29 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q40)
     have q42 := Tropic.Mag.ofUnit _ _ q34 _ (Tropic.Mag.negUnit _ _ _ q41)
     have q44 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q11 q20 _ (@Tropic.Lin.radd q11 q20 _ _ (@Tropic.spot_intro q11 q20 6 _ 29 rfl rfl) q15 _ (Tropic.spot_intro q11 q20 1 q15 29 rfl rfl) q7 _
       (Tropic.spot_intro q11 q20 4 q7 29 rfl rfl) rfl))
     have q45 := Tropic.spot_intro q11 q20 6 (hnatCast k) 29 rfl rfl
     have q46 := Tropic.Lin.ofGood _ _ true q15 false _ _ q45 (trop_hnatCast k)
     have q50 := fun (q43 : ¬Tropic.Promo q11 true q15 q7) => have q47 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q20 4 q7 29 rfl rfl) q43 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 6)) q46
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q47 :); (Tropic.Lin.finish q11 q20 true q15 true (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.spot_intro q11 q20 1 q15 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q48) 0
                                                                       (@Tropic.checked q11 q20 _ 29 rfl rfl) (Tropic.Step.pos_one q11) :)
     have q51 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q50)
     have q52 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
     let q53 := q3.bar
     have q54 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q3.u) q53 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
     have q55 := Tropic.Step.cmp_link q11 (Scale.v q3.r) q53 q15 (And.left q52) (Tropic.Step.cmp_z _ _ _ _ q54)
     have q56 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q11 q20 4 q7 29 rfl rfl) _ _ (Tropic.spot_intro q11 q20 5 q8 29 rfl rfl) rfl (Tropic.Step.cmp_link _ q32 _ _ q51 q55)
     have q61 := Tropic.Mag.ofUnit _ _ q34 _ (@Tropic.Mag.negUnit q11 q20 _ (@Tropic.Mag.ofPow q11 q20 q18 _ (@Tropic.spot_intro q11 q20 16 q18 29 rfl rfl) q19 _ (Tropic.spot_intro q11 q20 14 q19 29 rfl rfl) 4 rfl
       (@Tropic.Step.cmp_z q11 q34 q18 q15 q35)))
     have q62 := Tropic.Mag.plus _ _ _ _ q61 _ (@Tropic.Mag.times q11 q20 q34 _ (@Tropic.Mag.strong q11 q20 q34 q34 q15 _ (Tropic.spot_intro q11 q20 1 q15 29 rfl rfl) q18 _ (@Tropic.spot_intro q11 q20 16 q18 29 rfl rfl) q35 q55) 4)
     have q65 := fun (q63 : Tropic.Good q11 false false q8) => Tropic.Step.cmp_link _ q32 _ _ q51 q55 (@Iff.mp _ _ (@Tropic.Step.inv_good q11 q7 q8 rfl _ _) q63)
     have q69 := Tropic.Mag.ofUnit _ _ q34 _ q56
     have q70 := Tropic.Mag.plus _ _ _ _ q39 _ (Tropic.Mag.plus _ _ _ _ q42 _ q69)
     have q84 := fun (q82 : Tropic.Good q11 true true q8) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q50) (@Iff.mp _ _ (@Tropic.Step.inv_good q11 q7 q8 rfl _ _) q82)
     have q88 := Tropic.Mag.ofUnit _ _ q34 _ (Tropic.Mag.negUnit _ _ _ q38)
     have q89 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q88 2) _ q69
     have q96 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q50)
     have q100 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q3.h) q13 q15) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q52))
     have q101 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q20 2 q13 29 rfl rfl) _ _ (Tropic.spot_intro q11 q20 1 q15 29 rfl rfl) (@And.right _ _ (@And.right _ _ (@Settings.on_G q3))) (Tropic.Step.cmp_z _ _ _ _ q100)
       (Tropic.Mag.rootMark q11 q34)
     have q103 := Tropic.Step.cmp_link _ q32 _ _ (Tropic.Step.cost_lb q11 q13) (Tropic.Step.cmp_z _ _ _ _ q100)
     have q137 := @Iff.mp _ (¬Tropic.Cmp q11 q34 q15 q12) (@Iff.refl _) (Params.logSize_small _ mi)
     have q138 := Tropic.checked q11 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 1))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 4)))))))) 29 rfl rfl
     have q140 := fun (q1 : ¬q6 ≤ q8) => have q77 := (fun (q75 : ¬Tropic.Good q11 true false (Tropic.Op.sub q11 q6 q8)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q11 q6 q8) (@Tropic.Step.sign_cover q11 _ q75)) :);
       have q78 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q11 q20 12 _ 29 rfl rfl) (Classical.byContradiction q77) :); have q92 := (fun (q58 : Tropic.Cmp q11 q32 q7 q15) => have q67 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q11 q20 4 q7 29 rfl rfl) _ _ (Tropic.spot_intro q11 q20 1 q15 29 rfl rfl) q58 (Tropic.Step.cmp_link _ q32 _ _ q51 q55) (Tropic.Mag.twoMark q11 q34) :); have q72 := (fun (q60 : Tropic.Cmp q11 q32 q8 q16) =>
       have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q20 5 q8 29 rfl rfl) _ _ (Tropic.spot_intro q11 q20 8 q16 29 rfl rfl) q60 q65 (Tropic.Mag.twoMark q11 q34) :); have q68 := (Tropic.Mag.plus _ _ _ _ q62 _
       (Tropic.Mag.plus _ _ _ _ q66 _ q67) :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q20 14 q19 29 rfl rfl) _ _ (Tropic.spot_intro q11 q20 15 q4 29 rfl rfl) q40 q37 _ (Tropic.Mag.plus _ _ _ _ q70 _ q68)
       (@Tropic.checked q11 q20 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q71 :) :); have q73 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q20 8 q16 29 rfl rfl) q72 :); have q74 := (Tropic.Lin.times _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) q73 2 :); have q86 := (fun (q59 : ¬Tropic.Promo q11 true q8 q12) => have q79 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q20 3 q12 29 rfl rfl) q59 :);
       have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 12)) q78 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ _ q30 _ (Tropic.Lin.plus _ _ _ _ _ q74 _ q80) :);
       (Tropic.Lin.finish q11 q20 true q8 true (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.spot_intro q11 q20 5 q8 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 8)) 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9))
       (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 13)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))))) q81 0
       (@Tropic.checked q11 q20 _ 29 rfl rfl) q84 :) :); have q87 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q86) :); have q90 := (Tropic.Mag.plus _ _ _ _ q89 _ (@Tropic.Mag.plus q11 q20 q34 _
       (@Tropic.Mag.weak q11 q20 q34 q32 q8 _ (Tropic.spot_intro q11 q20 5 q8 29 rfl rfl) q12 _ (Tropic.spot_intro q11 q20 3 q12 29 rfl rfl) q87 q65 (Tropic.Mag.twoMark q11 q34)) _ q67) :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q11 q20 3 q12 29 rfl rfl) _ _ (Tropic.spot_intro q11 q20 1 q15 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Params.logSize_small _ i mi)) (Tropic.Step.cmp_link _ q32 _ _ q87 q65) _ q90
       (@Tropic.checked q11 q20 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :) :); have q93 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q20 1 q15 29 rfl rfl) q92 :); have q98 := (fun (q57 : ¬Tropic.Cmp q11 q32 q7
       (hnatCast k)) => have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))) q93 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q45 q57) :);
       have q95 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q20 _ q7 _ (@Tropic.Lin.radd q11 q20 _ _ q45 q15 _ (Tropic.spot_intro q11 q20 1 q15 29 rfl rfl) q7 _ (Tropic.spot_intro q11 q20 4 q7 29 rfl rfl) rfl)) _ q94 :);
       (Tropic.Lin.finish q11 q20 true q7 true (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.spot_intro q11 q20 4 q7 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot
       (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) q95 0
       (@Tropic.checked q11 q20 _ 29 rfl rfl) q96 :) :); have q99 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q98) (Tropic.Step.cmp_link _ q32 _ _ q51 q55) :); have q118 := (fun (q31 : Tropic.Cmp q11 q32 q8 q16) =>
       have q110 := (fun (q102 : Tropic.Cmp q11 q32 q14 q15) => have q104 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q20 0 q14 29 rfl rfl) _ _ (Tropic.spot_intro q11 q20 1 q15 29 rfl rfl) q102 q103
       (Tropic.Mag.twoMark q11 q34) :); have q105 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q20 0 q14 29 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q88 _ q104) (@Tropic.checked q11 q20 _ 29 rfl rfl) :);
       have q106 := (Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q11 q20 1 q15 29 rfl rfl) mk q99 q105 :); have q107 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q39 _ q42) _ (Tropic.Mag.plus _ _ _ _ q69 _ q106) :);
       have q108 := (Tropic.Mag.plus _ _ _ _ q107 _ (@Tropic.Mag.plus q11 q20 q34 _ q62 _ (@Tropic.Mag.plus q11 q20 q34 _ (@Tropic.Mag.weak q11 q20 q34 q32 q8 _ (Tropic.spot_intro q11 q20 5 q8 29 rfl rfl) q16 _
       (Tropic.spot_intro q11 q20 8 q16 29 rfl rfl) q31 q65 (Tropic.Mag.twoMark q11 q34)) _ (@Tropic.Mag.weak q11 q20 q34 q32 q7 _ (Tropic.spot_intro q11 q20 4 q7 29 rfl rfl) _ _ q45 (Classical.byContradiction q98)
       (Tropic.Step.cmp_link _ q32 _ _ q51 q55) (Tropic.Mag.twoMark q11 q34)))) :); have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q20 14 q19 29 rfl rfl) _ _ (Tropic.spot_intro q11 q20 15 q4 29 rfl rfl) q40 q37 _ q108
       (@Tropic.checked q11 q20 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q109 :) :); have q111 := (Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q11 q20 0 q14 29 rfl rfl) _ _ (Tropic.spot_intro q11 q20 2 q13 29 rfl rfl)
       (Tropic.Step.cost_ub _ _ q110) q103 (Tropic.Mag.twoMark q11 q34) :); have q112 := (Tropic.Mag.plus _ _ _ _ q88 _ (Tropic.Mag.plus _ _ _ _ q101 _ q111) :); have q113 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q11 q20 0 q14 29 rfl rfl) _ q112 (@Tropic.checked q11 q20 _ 29 rfl rfl) :); have q114 := (Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q11 q20 1 q15 29 rfl rfl) mk q99 q113 :);
       have q115 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q39 _ q42) _ (Tropic.Mag.plus _ _ _ _ q69 _ q114) :); have q116 := (Tropic.Mag.plus _ _ _ _ q115 _ (@Tropic.Mag.plus q11 q20 q34 _ q62 _ (@Tropic.Mag.plus q11 q20 q34 _
       (@Tropic.Mag.weak q11 q20 q34 q32 q8 _ (Tropic.spot_intro q11 q20 5 q8 29 rfl rfl) q16 _ (Tropic.spot_intro q11 q20 8 q16 29 rfl rfl) q31 q65 (Tropic.Mag.twoMark q11 q34)) _ (@Tropic.Mag.weak q11 q20 q34 q32 q7 _
       (Tropic.spot_intro q11 q20 4 q7 29 rfl rfl) _ _ q45 (Classical.byContradiction q98) (Tropic.Step.cmp_link _ q32 _ _ q51 q55) (Tropic.Mag.twoMark q11 q34)))) :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q11 q20 14 q19 29 rfl rfl) _ _ (Tropic.spot_intro q11 q20 15 q4 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))) q37 _ q116 (@Tropic.checked q11 q20 _ 29 rfl rfl) :);
       (Tropic.Mag.finish _ _ q117 :) :); have q119 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q20 8 q16 29 rfl rfl) q118 :); have q120 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 8))) q119 2 :); have q125 := (fun (q9 : ¬Tropic.Promo q11 true q8 q12) => have q121 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q20 3 q12 29 rfl rfl) q9 :); have q122 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 29 12)) q78 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q121 :); have q123 := (Tropic.Lin.plus _ _ _ _ _ q30 _ (Tropic.Lin.plus _ _ _ _ _ q120 _ q122) :); (Tropic.Lin.finish q11 q20 true q8 true
       (Tropic.Pack.spot (Nat.pow 29 5)) (@Tropic.spot_intro q11 _ 5 q8 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 29 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 8)) 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 7)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))))) q123 0
       (@Tropic.checked q11 q20 _ 29 rfl rfl) q84 :) :); have q126 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q125) :); have q131 := (fun (q127 : Tropic.Cmp q11 q32 q14 q15) =>
       have q128 := (Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q11 q20 1 q15 29 rfl rfl) mk q99 (@Tropic.Mag.forceMark q11 q20 q34 q13 _ (Tropic.spot_intro q11 q20 0 q14 29 rfl rfl) _ (@Tropic.Mag.plus q11 q20 q34 _ q88 _
       (@Tropic.Mag.weak q11 q20 q34 q32 q14 _ (Tropic.spot_intro q11 q20 0 q14 29 rfl rfl) q15 _ (Tropic.spot_intro q11 q20 1 q15 29 rfl rfl) q127 q103 (Tropic.Mag.twoMark q11 q34))) (@Tropic.checked q11 q20 _ 29 rfl rfl)) :);
       have q129 := (Tropic.Mag.plus _ _ _ _ q128 _ (@Tropic.Mag.plus q11 q20 q34 _ (@Tropic.Mag.weak q11 q20 q34 q32 q8 _ (Tropic.spot_intro q11 q20 5 q8 29 rfl rfl) q12 _ (Tropic.spot_intro q11 q20 3 q12 29 rfl rfl) q126 q65
       (Tropic.Mag.twoMark q11 q34)) _ (@Tropic.Mag.weak q11 q20 q34 q32 q7 _ (Tropic.spot_intro q11 q20 4 q7 29 rfl rfl) _ _ q45 (Classical.byContradiction q98) (Tropic.Step.cmp_link _ q32 _ _ q51 q55) (Tropic.Mag.twoMark q11 q34))) :);
       have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q20 3 q12 29 rfl rfl) _ _ (Tropic.spot_intro q11 q20 1 q15 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Params.logSize_small _ i mi))
       (Tropic.Step.cmp_link _ q32 _ _ q126 q65) _ (Tropic.Mag.plus _ _ _ _ q89 _ q129) (@Tropic.checked q11 q20 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q130 :) :); have q132 := (Tropic.Mag.weak _ _ _ q32 _ _
       (Tropic.spot_intro q11 q20 0 q14 29 rfl rfl) _ _ (Tropic.spot_intro q11 q20 2 q13 29 rfl rfl) (Tropic.Step.cost_ub _ _ q131) q103 (Tropic.Mag.twoMark q11 q34) :); have q133 := (Tropic.Mag.plus _ _ _ _ q88 _
       (Tropic.Mag.plus _ _ _ _ q101 _ q132) :); have q134 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q11 q20 0 q14 29 rfl rfl) _ q133 (@Tropic.checked q11 q20 _ 29 rfl rfl) :); have q135 := (Tropic.Mag.weak _ _ _ _ _ _ q45 _ _
       (Tropic.spot_intro q11 q20 1 q15 29 rfl rfl) mk q99 q134 :); have q136 := (Tropic.Mag.plus _ _ _ _ q135 _ (@Tropic.Mag.plus q11 q20 q34 _ (@Tropic.Mag.weak q11 q20 q34 q32 q8 _ (Tropic.spot_intro q11 q20 5 q8 29 rfl rfl) q12 _
       (Tropic.spot_intro q11 q20 3 q12 29 rfl rfl) q126 q65 (Tropic.Mag.twoMark q11 q34)) _ (@Tropic.Mag.weak q11 q20 q34 q32 q7 _ (Tropic.spot_intro q11 q20 4 q7 29 rfl rfl) _ _ q45 (Classical.byContradiction q98)
       (Tropic.Step.cmp_link _ q32 _ _ q51 q55) (Tropic.Mag.twoMark q11 q34))) :); have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q20 3 q12 29 rfl rfl) _ _ (Tropic.spot_intro q11 q20 1 q15 29 rfl rfl) q137
       (Tropic.Step.cmp_link _ q32 _ _ q126 q65) _ (Tropic.Mag.plus _ _ _ _ q89 _ q136) q138 :); (Tropic.Mag.finish _ _ q139 :)
     exact Classical.byContradiction q140)
  unfold toll; push_cast; linarith only [b]

variable [PlusPage z]

section
variable {f : z.Ribbon} {k : ℕˢ} (r : Polar.Ready z.G k) (fit : f.Fit k)
  (hs : z.Live s) (h : m.Full U) (heard : m.Hear U s)
  (preserve : ∀ j < k, (z.br s (f.gate j)).image (m.reach U s.mu) ≤ m.reach U s.mu)

include r fit hs h heard preserve

set_option maxHeartbeats 4000000 in
/-- Branch stability, integral case (`Polar`). -/
lemma stable_ok {A} (o : z.OkB A) (c : z.d.Mod (z.htB A)) :
    (z.br s A).image (m.reach U s.mu) ≤ m.reach U s.mu := by
  obtain ⟨a,calm,beat,eq⟩ := Params.Ribbon.unpack fit A o
  let ok j b := z.Beat j b ∧ z.CalmReel (toll (z.htB A) k j) b
  obtain ⟨next,en⟩ : ∃ next : (ℕˢ ⟶ᵢ z.Reel ⟶ᵢ HFin (Polar.samples k) ⟶ᵢ z.Reel),
      ∀ j b i, next j b i = z.wind j b (hval i) := by
    (suffices q0 : ∀ (capture : Type), ∀ (x24 : StationField), ∀ {x25 : ℕ}, ∀ (x26 : Finite capture), @Exists (ℕ → (ℕ → Matrix capture capture x24.K) → Fin (Nat.cast (nat_lit 4) * x25 + Nat.cast
       (nat_lit 4)) → ℕ → Matrix capture capture x24.K) (fun (next : ℕ → (ℕ → Matrix capture capture x24.K) → Fin (Nat.cast (nat_lit 4) * x25 + Nat.cast (nat_lit 4)) → ℕ → Matrix capture capture x24.K) =>
       ∀ (j : ℕ), ∀ (b : ℕ → Matrix capture capture x24.K), ∀ (i : Fin (Nat.cast (nat_lit 4) * x25 + Nat.cast (nat_lit 4))), @Eq (ℕ → Matrix capture capture x24.K) (next j b i) (fun (x31 : ℕ) => @HAdd.hAdd (Matrix capture capture x24.K)
       (Matrix capture capture x24.K) (Matrix capture capture x24.K) _ ((fun i => b (i % 2 ^ j)) x31) (@HMul.hMul (Matrix capture capture x24.K) (Matrix capture capture x24.K) (Matrix capture capture x24.K)
       (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture x24.K (@Fintype.ofFinite capture (Params.wind._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, capture⟩, x24⟩, b⟩, j⟩, x26⟩, i.val⟩)) _ _) (@HSMul.hSMul x24.K
       (Matrix capture capture x24.K) (Matrix capture capture x24.K) _ (Nat.cast i.val) (@OfNat.ofNat (Matrix capture capture x24.K) (nat_lit 1) (@One.toOfNat1 (Matrix capture capture x24.K) (@Matrix.one capture x24.K (fun a b =>
       Classical.propDecidable (a = b)) _ _)))) ((fun i => b (i % 2 ^ j + 2 ^ j) + -b (i % 2 ^ j)) x31)))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q5 := z.toParams
        let q6 := q5.L
        let q9 := fixed StationField
        let q10 := q5.k
        let q21 := Params.mat q5
        let q24 := Params.Reel q5
        let q26 := 4 * k
        let q33 := HFin (Polar.samples k)
        let q37 := Arr q33 q24
        let q40 := Arr q24 q37
        let q44 := Arr (fixed ℕ) q40
        have q139 := fun (q1 : ShelfModel.Stage) => have q137 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q6 q2) => have q13 := (Transfer.tr_fact (IsHFinite q6) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ q6 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q135 := (fun (q7 : ShelfModel.Sample → StationField) (q8 : Rep q1 q10 q7) => have q133 := (fun (q11 : ShelfModel.Sample → ℕ)
          (q12 : Rep q1 k q11) => have q131 := (fun (q14 : Reidx q1) (q15 : ∀ (i : ShelfModel.Sample), Finite (q2 (q14.run i))) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ)
          (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std q14.stage Type ℕ) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage)
          (@Rep.reidx q1 q4 _ _ q2 q3 q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => q2 (q14.run i)) q17 (@Rep.reidx q1 q4 _ _ q2 q3 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
          StationField) q9 _ q10 _ (fun i => q7 (q14.run i)) q18 (Rep.reidx q8 q14) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ q21 _ (fun i => Matrix (q2 (q14.run i)) (q2 (q14.run i)) (q7 (q14.run i)).K) q16 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ q24 _ (fun i => ℕ → Matrix (q2 (q14.run i)) (q2 (q14.run i)) (q7 (q14.run i)).K) (@Transfer.Prog.models_empty q14.stage) q23 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 4 k) _
          (@Transfer.Prog.models_push _ _ _ _ _ k _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx q1 _ _ k q11 q12 q14)) :);
          have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ (fun i => Nat.cast 4 * q11 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _
          (fun i => Nat.cast 4) q28 (@Transfer.tr_std q14.stage ℕ (Nat.cast 4)) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q26 4) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ (Polar.samples k) _ (fun i => Nat.cast 4 * q11 (q14.run i) + Nat.cast 4) (@Transfer.Prog.models_empty q14.stage) q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q31 :);
          have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q33 _ (fun i => Fin (Nat.cast 4 * q11 (q14.run i) + Nat.cast 4)) (@Transfer.Prog.models_empty q14.stage) q32 :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ q24 _ (fun i => ℕ → Matrix (q2 (q14.run i)) (q2 (q14.run i)) (q7 (q14.run i)).K) q34 q23 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q38 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ q37 _ (fun i => Fin (Nat.cast 4 * q11 (q14.run i) + Nat.cast 4) → ℕ → Matrix (q2 (q14.run i)) (q2 (q14.run i)) (q7 (q14.run i)).K) q25 q36 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q38 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q40 _ (fun i => (ℕ → Matrix (q2 (q14.run i)) (q2 (q14.run i)) (q7 (q14.run i)).K) → Fin (Nat.cast 4 * q11
          (q14.run i) + Nat.cast 4) → ℕ → Matrix (q2 (q14.run i)) (q2 (q14.run i)) (q7 (q14.run i)).K) q16 q39 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :); have q125 := (fun (q43 : NSA.Obj.El q44)
          (q45 : Reidx q14.stage) (q46 : (i : ShelfModel.Sample) → ℕ → (ℕ → Matrix (q2 (q14.run (q45.run i))) (q2 (q14.run (q45.run i))) (q7 (q14.run (q45.run i))).K) → Fin (Nat.cast 4 * q11 (q14.run (q45.run i)) + Nat.cast 4) → ℕ → Matrix
          (q2 (q14.run (q45.run i))) (q2 (q14.run (q45.run i))) (q7 (q14.run (q45.run i))).K) (q47 : Rep q45.stage q43 q46) => have q123 := (fun (q48 : NSA.Obj.El (fixed ℕ)) (q49 : Reidx q45.stage) (q50 : ShelfModel.Sample → ℕ)
          (q51 : Rep q49.stage q48 q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q49.stage) (@Transfer.tr_std q49.stage Type ℕ) :);
          have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => q2 (q14.run (q45.run (q49.run i)))) (@Transfer.Prog.models_empty q49.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
          (@Rep.reidx q1 q4 _ _ q2 q3 q14) q45) q49) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => q2 (q14.run (q45.run (q49.run i)))) q53 (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
          (@Rep.reidx q1 q4 _ _ q2 q3 q14) q45) q49) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => StationField) q9 _ q10 _ (fun i => q7 (q14.run (q45.run (q49.run i)))) q54 (@Rep.reidx _ q9 _ _ _ (@Rep.reidx _ q9 _ _ _
          (Rep.reidx q8 q14) q45) q49) :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _ (fun i => Matrix (q2 (q14.run
          (q45.run (q49.run i)))) (q2 (q14.run (q45.run (q49.run i)))) (q7 (q14.run (q45.run (q49.run i)))).K) q52 q56 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q57 :); have q64 := (Rep.reidx (Rep.reidx
          (Rep.reidx q12 q14) q45) q49 :); have q121 := (fun (q59 : NSA.Obj.El q24) (q60 : Reidx q49.stage) (q61 : (i : ShelfModel.Sample) → ℕ → Matrix (q2 (q14.run (q45.run (q49.run (q60.run i))))) (q2 (q14.run (q45.run (q49.run
          (q60.run i))))) (q7 (q14.run (q45.run (q49.run (q60.run i))))).K) (q62 : Rep q60.stage q59 q61) => have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i => Nat.cast 4) (@Transfer.Prog.models_empty q60.stage)
          (@Transfer.tr_std q60.stage ℕ (Nat.cast 4)) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q11 (q14.run (q45.run (q49.run (q60.run i))))) q63 (Rep.reidx q64 q60) :);
          have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 4 k) _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ (fun i => Nat.cast 4 * q11 (q14.run (q45.run (q49.run
          (q60.run i))))) (@Transfer.Prog.models_empty q60.stage) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i => Nat.cast 4) q67 (@Transfer.tr_std q60.stage ℕ (Nat.cast 4)) :);
          have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q26 4) _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Polar.samples k) _ (fun i => Nat.cast 4 * q11 (q14.run (q45.run
          (q49.run (q60.run i)))) + Nat.cast 4) (@Transfer.Prog.models_empty q60.stage) q69 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q70 :); have q85 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
          (@Rep.reidx q1 q4 _ _ q2 q3 q14) q45) q49) q60 :); have q119 := (fun (q72 : NSA.Obj.El q33) (q73 : Reidx q60.stage) (q74 : (i : ShelfModel.Sample) → Fin (Nat.cast 4 * q11 (q14.run (q45.run (q49.run (q60.run
          (q73.run i))))) + Nat.cast 4)) (q75 : Rep q73.stage q72 q74) => have q76 := (@ieval._proof_1 q33 q24 (ieval (ieval q43 q48) q59) q72 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 4 k) _
          (@Transfer.Prog.models_push _ _ _ _ _ k _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q73.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ k _ (Rep.reidx q64 q60) q73)) :);
          have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ (fun i => Nat.cast 4 * q11 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))) (@Transfer.Prog.models_empty q73.stage) q77 :);
          have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 4 _ (fun i => Nat.cast 4) q78 (@Transfer.tr_std q73.stage ℕ (Nat.cast 4)) :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat q26 4) _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Polar.samples k) _ (fun i => Nat.cast 4 * q11 (q14.run (q45.run (q49.run (q60.run (q73.run i))))) + Nat.cast 4)
          (@Transfer.Prog.models_empty q73.stage) q80 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q33 _ (fun i => Fin (Nat.cast 4 * q11 (q14.run
          (q45.run (q49.run (q60.run (q73.run i))))) + Nat.cast 4)) (@Transfer.Prog.models_empty q73.stage) q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ)
          (@Transfer.Prog.models_empty q73.stage) (@Transfer.tr_std q73.stage Type ℕ) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => q2 (q14.run (q45.run (q49.run (q60.run (q73.run i))))))
          (@Transfer.Prog.models_empty q73.stage) (Rep.reidx q85 q73) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6 _ (fun i => q2 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))) q86 (Rep.reidx q85 q73) :);
          have q88 := (Rep.reidx (@Rep.reidx _ q9 _ _ _ (@Rep.reidx _ q9 _ _ _ (@Rep.reidx _ q9 _ _ _ (Rep.reidx q8 q14) q45) q49) q60) q73 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => StationField) q9 _ q10 _ (fun i => q7
          (q14.run (q45.run (q49.run (q60.run (q73.run i)))))) q87 q88 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q21 _
          (fun i => Matrix (q2 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))) (q2 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))) (q7 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))).K) q84 q90 :);
          have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _ (fun i => ℕ → Matrix (q2 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))) (q2
          (q14.run (q45.run (q49.run (q60.run (q73.run i)))))) (q7 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))).K) q83 q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24 _ (fun i => ℕ → Matrix (q2 (q14.run
          (q45.run (q49.run (q60.run (q73.run i)))))) (q2 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))) (q7 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))).K) (@Transfer.Prog.models_empty q73.stage) q92 :);
          have q95 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q93 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q37 _ (fun i => Fin (Nat.cast 4 * q11 (q14.run (q45.run (q49.run (q60.run
          (q73.run i))))) + Nat.cast 4) → ℕ → Matrix (q2 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))) (q2 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))) (q7 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))).K) q94 q95 :);
          have q97 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q40 _ (fun i => (ℕ → Matrix (q2 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))) (q2
          (q14.run (q45.run (q49.run (q60.run (q73.run i)))))) (q7 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))).K) → Fin (Nat.cast 4 * q11 (q14.run (q45.run (q49.run (q60.run (q73.run i))))) + Nat.cast 4) → ℕ → Matrix (q2 (q14.run
          (q45.run (q49.run (q60.run (q73.run i)))))) (q2 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))) (q7 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))).K) q84 q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2 → ρ.2) q44 _ q43 _ (fun i => q46 (q49.run (q60.run (q73.run i)))) q98 (@Rep.reidx _ q44 _ q43 _ (@Rep.reidx _ q44 _ q43 _ (@Rep.reidx _ q44 _ q43 q46 q47 q49) q60) q73) :); have q100 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) (fixed ℕ) _ q48 _ (fun i => q50 (q60.run (q73.run i))) q99 (Rep.reidx (Rep.reidx q51 q60) q73) :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q40 q43 q48) _ q100 :);
          have q102 := (@Transfer.Prog.models_push q73.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q40 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty q24) q37) (ieval q43 q48) (fun i => ⟨⟨PUnit.unit, ℕ → Matrix (q2 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))) (q2 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))) (q7 (q14.run (q45.run
          (q49.run (q60.run (q73.run i)))))).K⟩, Fin (Nat.cast 4 * q11 (q14.run (q45.run (q49.run (q60.run (q73.run i))))) + Nat.cast 4) → ℕ → Matrix (q2 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))) (q2 (q14.run (q45.run (q49.run
          (q60.run (q73.run i)))))) (q7 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))).K⟩) (fun i => q46 (q49.run (q60.run (q73.run i))) (q50 (q60.run (q73.run i)))) q96 q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) q24 _ q59 _ (fun i => q61 (q73.run i)) q102 (@Rep.reidx _ q24 _ q59 q61 q62 q73) :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q24 q37 (ieval q43 q48) q59) _ q103 :);
          have q105 := (@Transfer.Prog.models_push q73.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q37 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty q33) q24) (ieval (ieval q43 q48) q59) (fun i => ⟨⟨PUnit.unit, Fin (Nat.cast 4 * q11 (q14.run (q45.run (q49.run (q60.run (q73.run i))))) + Nat.cast 4)⟩, ℕ → Matrix (q2 (q14.run (q45.run (q49.run
          (q60.run (q73.run i)))))) (q2 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))) (q7 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))).K⟩) (fun i => q46 (q49.run (q60.run (q73.run i))) (q50 (q60.run (q73.run i))) (q61
          (q73.run i))) q93 q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q33 _ q72 _ q74 q105 q75 :); have q108 := (fun (q107 : ShelfModel.Sample) => q15 (q45.run (q49.run (q60.run (q73.run q107)))) :);
          have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5.L _ (fun i => q2 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))) (@Transfer.Prog.models_empty q73.stage) (Rep.reidx q85 q73) :);
          have q110 := (Transfer.Prog.models_push _ (fun ρ => StationField) q9 _ q5.k _ (fun i => q7 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))) q109 q88 :); have q111 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q24 _ q59 _ (fun i => q61 (q73.run i)) q110 (Rep.reidx q62 q73) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q48 _ (fun i => q50 (q60.run (q73.run i))) q111 (Rep.reidx
          (Rep.reidx q51 q60) q73) :); have q113 := (@Transfer.Prog.models_assumeProof q73.stage ((_ : (ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ℕ → Matrix ρ.1.2 ρ.1.2 ρ.2.K)) × ℕ) (fun ρ => Finite ρ.1.1.1.2) _
          (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × (ℕ → Matrix ρ.1.2 ρ.1.2 ρ.2.K)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ =>
          ℕ → Matrix ρ.1.2 ρ.1.2 ρ.2.K) q24 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q6) q10) q59) q48) (Params.wind._proof_3 q5) (fun i =>
          ⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))⟩, q7 (q14.run (q45.run (q49.run (q60.run (q73.run i)))))⟩, q61 (q73.run i)⟩, q50 (q60.run (q73.run i))⟩) q108 q112 :);
          have q114 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q33 _ q72 _ q74 q81 q75 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Polar.samples k) q72) _ q114 :); have q116 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ (hval q72) _ (fun i => (q74 i).val) q113 q115 :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.wind._proof_2 q5 q48 q59 (hval q72)) _ q116 :); (Transfer.tr_eq _ _ (ieval (ieval
          (ieval q43 q48) q59) q72) (Params.wind q5 q48 q59 (hval q72)) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q76 _ q106) q117 :) :); (@Transfer.tr_all q60.stage q33 (fun i => Fin (Nat.cast 4 * q11 (q14.run (q45.run (q49.run
          (q60.run i)))) + Nat.cast 4)) (fun i => ieval (ieval (ieval q43 q48) q59) i = Params.wind q5 q48 q59 (hval i)) (fun (i : ShelfModel.Sample) => fun (x98 : Fin (Nat.cast 4 * q11 (q14.run (q45.run (q49.run
          (q60.run i)))) + Nat.cast 4)) => @Eq (ℕ → Matrix (q2 (q14.run (q45.run (q49.run (q60.run i))))) (q2 (q14.run (q45.run (q49.run (q60.run i))))) (q7 (q14.run (q45.run (q49.run (q60.run i))))).K) (q46 (q49.run (q60.run i)) (q50
          (q60.run i)) (q61 i) x98) (fun (x99 : ℕ) => @HAdd.hAdd (Matrix (q2 (q14.run (q45.run (q49.run (q60.run i))))) (q2 (q14.run (q45.run (q49.run (q60.run i))))) (q7 (q14.run (q45.run (q49.run (q60.run i))))).K) (Matrix (q2 (q14.run
          (q45.run (q49.run (q60.run i))))) (q2 (q14.run (q45.run (q49.run (q60.run i))))) (q7 (q14.run (q45.run (q49.run (q60.run i))))).K) (Matrix (q2 (q14.run (q45.run (q49.run (q60.run i))))) (q2 (q14.run (q45.run (q49.run
          (q60.run i))))) (q7 (q14.run (q45.run (q49.run (q60.run i))))).K) _ (q61 i (x99 % 2 ^ q50 (q60.run i))) (@HMul.hMul (Matrix (q2 (q14.run (q45.run (q49.run (q60.run i))))) (q2 (q14.run (q45.run (q49.run (q60.run i))))) (q7 (q14.run
          (q45.run (q49.run (q60.run i))))).K) (Matrix (q2 (q14.run (q45.run (q49.run (q60.run i))))) (q2 (q14.run (q45.run (q49.run (q60.run i))))) (q7 (q14.run (q45.run (q49.run (q60.run i))))).K) (Matrix (q2 (q14.run (q45.run (q49.run
          (q60.run i))))) (q2 (q14.run (q45.run (q49.run (q60.run i))))) (q7 (q14.run (q45.run (q49.run (q60.run i))))).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q2 (q14.run (q45.run (q49.run (q60.run i))))) (q2 (q14.run (q45.run
          (q49.run (q60.run i))))) (q2 (q14.run (q45.run (q49.run (q60.run i))))) ((q7 (q14.run (q45.run (q49.run (q60.run i))))).K) (Fintype.ofFinite (q2 (q14.run (q45.run (q49.run (q60.run i)))))) _ _) (@HSMul.hSMul ((q7 (q14.run (q45.run
          (q49.run (q60.run i))))).K) (Matrix (q2 (q14.run (q45.run (q49.run (q60.run i))))) (q2 (q14.run (q45.run (q49.run (q60.run i))))) (q7 (q14.run (q45.run (q49.run (q60.run i))))).K) (Matrix (q2 (q14.run (q45.run (q49.run
          (q60.run i))))) (q2 (q14.run (q45.run (q49.run (q60.run i))))) (q7 (q14.run (q45.run (q49.run (q60.run i))))).K) _ (Nat.cast x98.val) (@OfNat.ofNat (Matrix (q2 (q14.run (q45.run (q49.run (q60.run i))))) (q2 (q14.run (q45.run
          (q49.run (q60.run i))))) (q7 (q14.run (q45.run (q49.run (q60.run i))))).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q2 (q14.run (q45.run (q49.run (q60.run i))))) (q2 (q14.run (q45.run (q49.run (q60.run i))))) (q7 (q14.run (q45.run
          (q49.run (q60.run i))))).K) (@Matrix.one (q2 (q14.run (q45.run (q49.run (q60.run i))))) ((q7 (q14.run (q45.run (q49.run (q60.run i))))).K) (fun a b => Classical.propDecidable (a = b)) _ _)))) (q61 i (x99 % 2 ^ q50
          (q60.run i) + 2 ^ q50 (q60.run i)) + -q61 i (x99 % 2 ^ q50 (q60.run i)))))) q71 q119 :) :); (@Transfer.tr_all q49.stage q24 (fun i => ℕ → Matrix (q2 (q14.run (q45.run (q49.run i)))) (q2 (q14.run (q45.run (q49.run i)))) (q7
          (q14.run (q45.run (q49.run i)))).K) (fun b => ∀ (i : NSA.Obj.El q33), ieval (ieval (ieval q43 q48) b) i = Params.wind q5 q48 b (hval i)) (fun (i : ShelfModel.Sample) => fun (b : ℕ → Matrix (q2 (q14.run (q45.run (q49.run i)))) (q2
          (q14.run (q45.run (q49.run i)))) (q7 (q14.run (q45.run (q49.run i)))).K) => ∀ (x86 : Fin (Nat.cast 4 * q11 (q14.run (q45.run (q49.run i))) + Nat.cast 4)), @Eq (ℕ → Matrix (q2 (q14.run (q45.run (q49.run i)))) (q2 (q14.run (q45.run
          (q49.run i)))) (q7 (q14.run (q45.run (q49.run i)))).K) (q46 (q49.run i) (q50 i) b x86) (fun (x87 : ℕ) => @HAdd.hAdd (Matrix (q2 (q14.run (q45.run (q49.run i)))) (q2 (q14.run (q45.run (q49.run i)))) (q7 (q14.run (q45.run
          (q49.run i)))).K) (Matrix (q2 (q14.run (q45.run (q49.run i)))) (q2 (q14.run (q45.run (q49.run i)))) (q7 (q14.run (q45.run (q49.run i)))).K) (Matrix (q2 (q14.run (q45.run (q49.run i)))) (q2 (q14.run (q45.run (q49.run i)))) (q7
          (q14.run (q45.run (q49.run i)))).K) _ (b (x87 % 2 ^ q50 i)) (@HMul.hMul (Matrix (q2 (q14.run (q45.run (q49.run i)))) (q2 (q14.run (q45.run (q49.run i)))) (q7 (q14.run (q45.run (q49.run i)))).K) (Matrix (q2 (q14.run (q45.run
          (q49.run i)))) (q2 (q14.run (q45.run (q49.run i)))) (q7 (q14.run (q45.run (q49.run i)))).K) (Matrix (q2 (q14.run (q45.run (q49.run i)))) (q2 (q14.run (q45.run (q49.run i)))) (q7 (q14.run (q45.run (q49.run i)))).K)
          (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q2 (q14.run (q45.run (q49.run i)))) (q2 (q14.run (q45.run (q49.run i)))) (q2 (q14.run (q45.run (q49.run i)))) ((q7 (q14.run (q45.run (q49.run i)))).K) (Fintype.ofFinite (q2 (q14.run
          (q45.run (q49.run i))))) _ _) (@HSMul.hSMul ((q7 (q14.run (q45.run (q49.run i)))).K) (Matrix (q2 (q14.run (q45.run (q49.run i)))) (q2 (q14.run (q45.run (q49.run i)))) (q7 (q14.run (q45.run (q49.run i)))).K) (Matrix (q2 (q14.run
          (q45.run (q49.run i)))) (q2 (q14.run (q45.run (q49.run i)))) (q7 (q14.run (q45.run (q49.run i)))).K) _ (Nat.cast x86.val) (@OfNat.ofNat (Matrix (q2 (q14.run (q45.run (q49.run i)))) (q2 (q14.run (q45.run (q49.run i)))) (q7 (q14.run
          (q45.run (q49.run i)))).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q2 (q14.run (q45.run (q49.run i)))) (q2 (q14.run (q45.run (q49.run i)))) (q7 (q14.run (q45.run (q49.run i)))).K) (@Matrix.one (q2 (q14.run (q45.run (q49.run i)))) ((q7
          (q14.run (q45.run (q49.run i)))).K) (fun a b => Classical.propDecidable (a = b)) _ _)))) (b (x87 % 2 ^ q50 i + 2 ^ q50 i) + -b (x87 % 2 ^ q50 i))))) q58 q121 :) :); (@Transfer.tr_all q45.stage (fixed ℕ) (fun i => ℕ) (fun j =>
          ∀ (b : NSA.Obj.El q24) (i : NSA.Obj.El q33), ieval (ieval (ieval q43 j) b) i = Params.wind q5 j b (hval i)) (fun (i : ShelfModel.Sample) => fun (j : ℕ) => ∀ (b : ℕ → Matrix (q2 (q14.run (q45.run i))) (q2 (q14.run (q45.run i))) (q7
          (q14.run (q45.run i))).K), ∀ (x75 : Fin (Nat.cast 4 * q11 (q14.run (q45.run i)) + Nat.cast 4)), @Eq (ℕ → Matrix (q2 (q14.run (q45.run i))) (q2 (q14.run (q45.run i))) (q7 (q14.run (q45.run i))).K) (q46 i j b x75) (fun (x76 : ℕ) =>
          @HAdd.hAdd (Matrix (q2 (q14.run (q45.run i))) (q2 (q14.run (q45.run i))) (q7 (q14.run (q45.run i))).K) (Matrix (q2 (q14.run (q45.run i))) (q2 (q14.run (q45.run i))) (q7 (q14.run (q45.run i))).K) (Matrix (q2 (q14.run (q45.run i)))
          (q2 (q14.run (q45.run i))) (q7 (q14.run (q45.run i))).K) _ (b (x76 % 2 ^ j)) (@HMul.hMul (Matrix (q2 (q14.run (q45.run i))) (q2 (q14.run (q45.run i))) (q7 (q14.run (q45.run i))).K) (Matrix (q2 (q14.run (q45.run i))) (q2 (q14.run
          (q45.run i))) (q7 (q14.run (q45.run i))).K) (Matrix (q2 (q14.run (q45.run i))) (q2 (q14.run (q45.run i))) (q7 (q14.run (q45.run i))).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q2 (q14.run (q45.run i))) (q2 (q14.run
          (q45.run i))) (q2 (q14.run (q45.run i))) ((q7 (q14.run (q45.run i))).K) (Fintype.ofFinite (q2 (q14.run (q45.run i)))) _ _) (@HSMul.hSMul ((q7 (q14.run (q45.run i))).K) (Matrix (q2 (q14.run (q45.run i))) (q2 (q14.run (q45.run i)))
          (q7 (q14.run (q45.run i))).K) (Matrix (q2 (q14.run (q45.run i))) (q2 (q14.run (q45.run i))) (q7 (q14.run (q45.run i))).K) _ (Nat.cast x75.val) (@OfNat.ofNat (Matrix (q2 (q14.run (q45.run i))) (q2 (q14.run (q45.run i))) (q7
          (q14.run (q45.run i))).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q2 (q14.run (q45.run i))) (q2 (q14.run (q45.run i))) (q7 (q14.run (q45.run i))).K) (@Matrix.one (q2 (q14.run (q45.run i))) ((q7 (q14.run (q45.run i))).K) (fun a b =>
          Classical.propDecidable (a = b)) _ _)))) (b (x76 % 2 ^ j + 2 ^ j) + -b (x76 % 2 ^ j))))) (@Transfer.tr_std q45.stage Type ℕ) q123 :) :); have q126 := (@Transfer.tr_ex q14.stage q44 (fun i => ℕ → (ℕ → Matrix (q2 (q14.run i)) (q2
          (q14.run i)) (q7 (q14.run i)).K) → Fin (Nat.cast 4 * q11 (q14.run i) + Nat.cast 4) → ℕ → Matrix (q2 (q14.run i)) (q2 (q14.run i)) (q7 (q14.run i)).K) (fun next => ∀ (j : NSA.Obj.El (fixed ℕ)) (b : NSA.Obj.El q24)
          (i : NSA.Obj.El q33), ieval (ieval (ieval next j) b) i = Params.wind q5 j b (hval i)) (fun (i : ShelfModel.Sample) => fun (next : ℕ → (ℕ → Matrix (q2 (q14.run i)) (q2 (q14.run i)) (q7 (q14.run i)).K) → Fin (Nat.cast 4 * q11
          (q14.run i) + Nat.cast 4) → ℕ → Matrix (q2 (q14.run i)) (q2 (q14.run i)) (q7 (q14.run i)).K) => ∀ (j : ℕ), ∀ (b : ℕ → Matrix (q2 (q14.run i)) (q2 (q14.run i)) (q7 (q14.run i)).K), ∀ (x72 : Fin (Nat.cast 4 * q11
          (q14.run i) + Nat.cast 4)), @Eq (ℕ → Matrix (q2 (q14.run i)) (q2 (q14.run i)) (q7 (q14.run i)).K) (next j b x72) (fun (x73 : ℕ) => @HAdd.hAdd (Matrix (q2 (q14.run i)) (q2 (q14.run i)) (q7 (q14.run i)).K) (Matrix (q2 (q14.run i))
          (q2 (q14.run i)) (q7 (q14.run i)).K) (Matrix (q2 (q14.run i)) (q2 (q14.run i)) (q7 (q14.run i)).K) _ (b (x73 % 2 ^ j)) (@HMul.hMul (Matrix (q2 (q14.run i)) (q2 (q14.run i)) (q7 (q14.run i)).K) (Matrix (q2 (q14.run i)) (q2
          (q14.run i)) (q7 (q14.run i)).K) (Matrix (q2 (q14.run i)) (q2 (q14.run i)) (q7 (q14.run i)).K) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (q2 (q14.run i)) (q2 (q14.run i)) (q2 (q14.run i)) ((q7 (q14.run i)).K)
          (Fintype.ofFinite (q2 (q14.run i))) _ _) (@HSMul.hSMul ((q7 (q14.run i)).K) (Matrix (q2 (q14.run i)) (q2 (q14.run i)) (q7 (q14.run i)).K) (Matrix (q2 (q14.run i)) (q2 (q14.run i)) (q7 (q14.run i)).K) _ (Nat.cast x72.val)
          (@OfNat.ofNat (Matrix (q2 (q14.run i)) (q2 (q14.run i)) (q7 (q14.run i)).K) (nat_lit 1) (@One.toOfNat1 (Matrix (q2 (q14.run i)) (q2 (q14.run i)) (q7 (q14.run i)).K) (@Matrix.one (q2 (q14.run i)) ((q7 (q14.run i)).K) (fun a b =>
          Classical.propDecidable (a = b)) _ _)))) (b (x73 % 2 ^ j + 2 ^ j) + -b (x73 % 2 ^ j))))) q42 q125 :); have q129 := (fun (q127 : ShelfModel.Sample) => @q0 _ (q7 (q14.run q127)) (q11 (q14.run q127)) (q15 q127) :);
          (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q126 q129) :) :); (Transfer.dischargeProof _ _ _ (id (Params.wind._proof_3 q5)) _ q13 q131 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q133 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q135 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q137 :)
        exact Transfer.doneClose _ _ q139); clear k r fit preserve beat ok; intro capture capture k capture); exact ⟨_,fun _ _ _ => rfl⟩

  have lok : Legal ok := by
    obtain ⟨p,e⟩ : ∃ p : (ℕˢ ⟶ᵢ IPred z.Reel), ∀ j a, ok j a ↔ a ∈ p j := by
      unfold ok; (suffices q0 : ∀ (capture : Type) (capture_1 : StationField) (capture_2 : ℕ) {A : Gal(capture_1.K/ℚ) → Matrix capture capture capture_1.K} {k : ℕ}, ∃ (p : ℕ → (ℕ → Matrix capture capture capture_1.K) → Prop), ∀ (j : ℕ)
                    (a : ℕ → Matrix capture capture capture_1.K), ((∀ (i : ℕ), a (i % Nat.cast (R := ℕ) (nat_lit 2) ^ j) = a i) ∧ ∀ (i : ℕ), Integral (a i) ∧ rowHt (a i) / Nat.cast (R := ℝ) capture_2 ≤ (⨆ (i : Gal(capture_1.K/ℚ)), rowHt
                    (A i)) / Nat.cast (R := ℝ) capture_2 + (Nat.cast (R := ℝ) k - Nat.cast (R := ℝ) j) * (Nat.cast (R := ℝ) k + OfNat.ofNat (nat_lit 1))⁻¹) ↔ p j a from (by
                     set_option backward.isDefEq.respectTransparency false in
                     let q4 := GermKit.U.standard Type
                     let q5 := z.toParams
                     let q6 := q5.toSettings
                     let q7 := q6.L
                     let q10 := fixed StationField
                     let q11 := q5.k
                     let q14 := q6.n
                     let q22 := Params.mat q5
                     let q28 := Params.branch q5
                     let q38 := Params.Reel q5
                     let q42 := IPred q38
                     let q46 := Arr (fixed ℕ) q42
                     let q78 := Arr (fixed ℕ) q22
                     let q110 := hnatCast (α := ℝ) q14
                     let q113 := fixed ℝ
                     let q120 := Params.htB q5 A
                     let q122 := hnatCast (α := ℝ) k + 1
                     let q123 := q122⁻¹
                     have q125 := Params.htB._proof_1 q5 A
                     let q126 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K)) (fun ρ => ℝ) (fun ρ => ⨆ i, rowHt (ρ.2 i)) (Transfer.Prog.push
                       ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) q28 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                       StationField) q10 Transfer.Prog.empty q11) q7) A) q113 q125
                     have q127 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q126 q110
                     have q144 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast (α := ℝ) k) 1
                     have q199 := fun (q1 : ShelfModel.Stage) => have q197 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q7 q2) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ q2
                       (@Transfer.Prog.models_empty q1) q3 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ q2 q18 q3 :); have q195 := (fun (q8 : ShelfModel.Sample → StationField) (q9 : Rep q1 q11 q8) =>
                       have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ q11 _ q8 (@Transfer.Prog.models_empty q1) q9 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q15 :);
                       have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (NF.Gal q11) _ (fun i => Gal((q8 i).K/ℚ)) (@Transfer.Prog.models_empty q1) q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                       StationField) q10 _ q11 _ q8 q19 q9 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q22 _ (fun i => Matrix
                       (q2 i) (q2 i) (q8 i).K) q17 q21 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q193 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q1 q14 q12) => have q192 := (fun
                       (q25 : Reidx q1) (q26 : (i : ShelfModel.Sample) → Gal((q8 (q25.run i)).K/ℚ) → Matrix (q2 (q25.run i)) (q2 (q25.run i)) (q8 (q25.run i)).K) (q27 : Rep q25.stage A q26) => have q31 := (Transfer.Prog.models_push _
                       (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage Type ℕ) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q2
                       (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q25) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q2 (q25.run i)) q32
                       (@Rep.reidx q1 q4 _ _ q2 q3 q25) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ q11 _ (fun i => q8 (q25.run i)) q33 (Rep.reidx q9 q25) :); have q35 := (Transfer.Prog.rep_readType _
                       (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q22 _ (fun i => Matrix (q2 (q25.run i)) (q2 (q25.run i)) (q8 (q25.run i)).K) q31 q35 :);
                       have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q38 _ (fun i => ℕ → Matrix (q2 (q25.run i)) (q2 (q25.run i)) (q8
                       (q25.run i)).K) (@Transfer.Prog.models_empty q25.stage) q37 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q39 (@Transfer.tr_std q25.stage Type Prop) :);
                       have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i => (ℕ → Matrix (q2 (q25.run i)) (q2 (q25.run i)) (q8
                       (q25.run i)).K) → Prop) q31 q41 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :); have q190 := (fun (q29 : ShelfModel.Sample → ℕ) (q30 : Rep q25.stage k q29) => have q184 := (fun
                       (q45 : NSA.Obj.El q46) (q47 : Reidx q25.stage) (q48 : (i : ShelfModel.Sample) → ℕ → (ℕ → Matrix (q2 (q25.run (q47.run i))) (q2 (q25.run (q47.run i))) (q8 (q25.run (q47.run i))).K) → Prop)
                       (q49 : Rep q47.stage q45 q48) => have q182 : (∀ (q50 : NSA.Obj.El (fixed ℕ)) (q51 : Reidx q47.stage) (q52 : ShelfModel.Sample → ℕ), Rep q51.stage q50 q52 → Transfer.Tr q51.stage
                                                          (∀ (x : NSA.Obj.El q38), Params.Beat q5 q50 x ∧ Params.CalmReel q5 (toll q120 k q50) x ↔ x ∈ ieval q45 q50) fun i => ∀ (y : ℕ → Matrix (q2 (q25.run (q47.run (q51.run i)))) (q2
                                                          (q25.run (q47.run (q51.run i)))) (q8 (q25.run (q47.run (q51.run i)))).K), ((∀ (i_1 : ℕ), y (i_1 % Nat.cast (R := ℕ) 2 ^ q52 i) = y i_1) ∧ ∀ (i_1 : ℕ), Integral (y i_1) ∧ rowHt
                                                          (y i_1) / Nat.cast (R := ℝ) (q12 (q25.run (q47.run (q51.run i)))) ≤ (⨆ i_2, rowHt (q26 (q47.run (q51.run i)) i_2)) / Nat.cast (R := ℝ) (q12 (q25.run (q47.run
                                                          (q51.run i)))) + (Nat.cast (R := ℝ) (q29 (q47.run (q51.run i))) - Nat.cast (R := ℝ) (q52 i)) * (Nat.cast (R := ℝ) (q29 (q47.run (q51.run i))) + 1)⁻¹) ↔ q48 (q51.run i)
                                                          (q52 i) y :) := (fun (q50 : NSA.Obj.El (fixed ℕ)) (q51 : Reidx q47.stage) (q52 : ShelfModel.Sample → ℕ) (q53 : Rep q51.stage q50 q52) => have q54 := (Transfer.Prog.models_push _
                       (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q51.stage) (@Transfer.tr_std q51.stage Type ℕ) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q2 (q25.run
                       (q47.run (q51.run i)))) (@Transfer.Prog.models_empty q51.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx q1 q4 _ _ q2 q3 q25) q47) q51) :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
                       Type) q4 _ q7 _ (fun i => q2 (q25.run (q47.run (q51.run i)))) q55 (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx q1 q4 _ _ q2 q3 q25) q47) q51) :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
                       StationField) q10 _ q11 _ (fun i => q8 (q25.run (q47.run (q51.run i)))) q56 (@Rep.reidx _ q10 _ _ _ (@Rep.reidx _ q10 _ _ _ (Rep.reidx q9 q25) q47) q51) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ =>
                       Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q22 _ (fun i => Matrix (q2 (q25.run (q47.run (q51.run i)))) (q2 (q25.run (q47.run (q51.run i)))) (q8 (q25.run
                       (q47.run (q51.run i)))).K) q54 q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :); let q121 := (hnatCast (α := ℝ) k - hnatCast (α := ℝ) q50 :); let q124 := (q121 * q123 :);
                       have q135 := (@instSubHy._proof_1 ℝ Real.instSub (hnatCast (α := ℝ) k) (hnatCast (α := ℝ) q50) :); let q152 := (toll q120 k q50 :); have q180 := (fun (q61 : NSA.Obj.El q38) (q62 : Reidx q51.stage)
                       (q63 : (i : ShelfModel.Sample) → ℕ → Matrix (q2 (q25.run (q47.run (q51.run (q62.run i))))) (q2 (q25.run (q47.run (q51.run (q62.run i))))) (q8 (q25.run (q47.run (q51.run (q62.run i))))).K)
                       (q64 : Rep q62.stage q61 q63) => have q71 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx q1 q4 _ _ q2 q3 q25) q47) q51) q62 :);
                       have q88 : (∀ (q65 : NSA.Obj.El (fixed ℕ)), ∀ (q66 : Reidx q62.stage), ∀ (q67 : ShelfModel.Sample → ℕ), (Rep q66.stage q65 q67) → @Transfer.Tr q66.stage (ieval q61 (q65 % 2 ^ q50) = ieval q61 q65) (fun
                         (i : ShelfModel.Sample) => @Eq ((@Sigma.mk (@Sigma (@Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) fun (ρ : @Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun
                         (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) => @Sigma.snd Unit (fun (ρ : Unit) => Type) (@Sigma.fst (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) → @Sigma.snd
                         (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) (fun (ρ : @Sigma (@Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) fun
                         (ρ : @Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) => @Sigma.snd Unit (fun (ρ : Unit) => Type) (@Sigma.fst (@Sigma Unit fun (ρ : Unit) => Type) (fun
                         (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) → @Sigma.snd (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) => @Sigma.snd Unit (fun (ρ : Unit) => Type)
                         (@Sigma.fst (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) (@Sigma.fst (@Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type)
                         (fun (ρ : @Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) => @Sigma.snd Unit (fun (ρ : Unit) => Type) (@Sigma.fst (@Sigma Unit fun (ρ : Unit) => Type) (fun
                         (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) → @Sigma.snd (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) ρ))) (@Sigma.mk (@Sigma (@Sigma Unit fun (ρ : Unit) =>
                         Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) (fun (ρ : @Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) => @Sigma.snd Unit (fun (ρ : Unit) => Type)
                         (@Sigma.fst (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) → @Sigma.snd (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ)
                         (@Sigma.mk (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) (@Sigma.mk Unit (fun (ρ : Unit) => Type) Unit.unit Nat) (Matrix (q2 (@Reidx.run q1 q25 (@Reidx.run
                         (@Reidx.stage q1 q25) q47 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q25) q47) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
                         (@Reidx.stage q1 q25) q47) q51) q62) q66 i)))))) (q2 (@Reidx.run q1 q25 (@Reidx.run (@Reidx.stage q1 q25) q47 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q25) q47) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage
                         (@Reidx.stage q1 q25) q47) q51) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62) q66 i)))))) (q8 (@Reidx.run q1 q25 (@Reidx.run (@Reidx.stage q1 q25) q47 (@Reidx.run
                         (@Reidx.stage (@Reidx.stage q1 q25) q47) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
                         (@Reidx.stage q1 q25) q47) q51) q62) q66 i)))))).K)) (q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62) q66 i))) (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod)
                         (q67 i) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@Nat.cast Nat instNatCastNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (q52 (@Reidx.run
                         (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62) q66 i)))))).1.1.2) ((@Sigma.mk (@Sigma (@Sigma (@Sigma Unit
                         fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) fun (ρ : @Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) => @Sigma.snd Unit (fun
                         (ρ : Unit) => Type) (@Sigma.fst (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) → @Sigma.snd (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun
                         (ρ : Unit) => Type) => Type) ρ) (fun (ρ : @Sigma (@Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) fun (ρ : @Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun
                         (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) => @Sigma.snd Unit (fun (ρ : Unit) => Type) (@Sigma.fst (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) → @Sigma.snd
                         (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) => @Sigma.snd Unit (fun (ρ : Unit) => Type) (@Sigma.fst (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun
                         (ρ : Unit) => Type) => Type) (@Sigma.fst (@Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) (fun (ρ : @Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit
                         fun (ρ : Unit) => Type) => Type) => @Sigma.snd Unit (fun (ρ : Unit) => Type) (@Sigma.fst (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) → @Sigma.snd (@Sigma Unit fun
                         (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) ρ))) (@Sigma.mk (@Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) (fun (ρ : @Sigma
                         (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) => @Sigma.snd Unit (fun (ρ : Unit) => Type) (@Sigma.fst (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun
                         (ρ : Unit) => Type) => Type) ρ) → @Sigma.snd (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) (@Sigma.mk (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun
                         (ρ : Unit) => Type) => Type) (@Sigma.mk Unit (fun (ρ : Unit) => Type) Unit.unit Nat) (Matrix (q2 (@Reidx.run q1 q25 (@Reidx.run (@Reidx.stage q1 q25) q47 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q25) q47) q51
                         (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62) q66 i)))))) (q2 (@Reidx.run q1 q25 (@Reidx.run
                         (@Reidx.stage q1 q25) q47 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q25) q47) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
                         (@Reidx.stage q1 q25) q47) q51) q62) q66 i)))))) (q8 (@Reidx.run q1 q25 (@Reidx.run (@Reidx.stage q1 q25) q47 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q25) q47) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage
                         (@Reidx.stage q1 q25) q47) q51) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62) q66 i)))))).K)) (q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
                         (@Reidx.stage q1 q25) q47) q51) q62) q66 i))) (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod) (q67 i) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))
                         (@Nat.cast Nat instNatCastNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (q52 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage
                         (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62) q66 i)))))).1.2 (@Sigma.mk (@Sigma (@Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) fun (ρ : @Sigma (@Sigma Unit
                         fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) => @Sigma.snd Unit (fun (ρ : Unit) => Type) (@Sigma.fst (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) =>
                         Type) => Type) ρ) → @Sigma.snd (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) (fun (ρ : @Sigma (@Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun
                         (ρ : Unit) => Type) => Type) fun (ρ : @Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) => @Sigma.snd Unit (fun (ρ : Unit) => Type) (@Sigma.fst (@Sigma Unit fun
                         (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) → @Sigma.snd (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) => @Sigma.snd Unit (fun
                         (ρ : Unit) => Type) (@Sigma.fst (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) (@Sigma.fst (@Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun
                         (ρ : Unit) => Type) => Type) (fun (ρ : @Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) => @Sigma.snd Unit (fun (ρ : Unit) => Type) (@Sigma.fst (@Sigma Unit fun
                         (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) → @Sigma.snd (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) ρ))) (@Sigma.mk (@Sigma
                         (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) (fun (ρ : @Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) =>
                         @Sigma.snd Unit (fun (ρ : Unit) => Type) (@Sigma.fst (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) → @Sigma.snd (@Sigma Unit fun (ρ : Unit) => Type) (fun
                         (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) (@Sigma.mk (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) (@Sigma.mk Unit (fun (ρ : Unit) => Type) Unit.unit Nat)
                         (Matrix (q2 (@Reidx.run q1 q25 (@Reidx.run (@Reidx.stage q1 q25) q47 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q25) q47) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62 (@Reidx.run
                         (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62) q66 i)))))) (q2 (@Reidx.run q1 q25 (@Reidx.run (@Reidx.stage q1 q25) q47 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q25) q47) q51
                         (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62) q66 i)))))) (q8 (@Reidx.run q1 q25 (@Reidx.run
                         (@Reidx.stage q1 q25) q47 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q25) q47) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
                         (@Reidx.stage q1 q25) q47) q51) q62) q66 i)))))).K)) (q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62) q66 i))) (@HMod.hMod Nat Nat Nat (@instHMod Nat Nat.instMod)
                         (q67 i) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@Nat.cast Nat instNatCastNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (q52 (@Reidx.run
                         (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62) q66 i)))))).2) ((@Sigma.mk (@Sigma (@Sigma
                         (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun
                         (ρ : PUnit.{1}) => Type) => Type) => ρ.1.2 → ρ.2) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma
                         (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => ρ.1.2 → ρ.2) => ρ.1.1.2) (@Sigma.mk (@Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit
                         fun (ρ : Unit) => Type) => Type) (fun (ρ : @Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) => @Sigma.snd Unit (fun (ρ : Unit) => Type) (@Sigma.fst (@Sigma Unit fun
                         (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) → @Sigma.snd (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) (@Sigma.mk (@Sigma Unit fun
                         (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) (@Sigma.mk Unit (fun (ρ : Unit) => Type) Unit.unit Nat) (Matrix (q2 (@Reidx.run q1 q25 (@Reidx.run (@Reidx.stage q1 q25) q47 (@Reidx.run
                         (@Reidx.stage (@Reidx.stage q1 q25) q47) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
                         (@Reidx.stage q1 q25) q47) q51) q62) q66 i)))))) (q2 (@Reidx.run q1 q25 (@Reidx.run (@Reidx.stage q1 q25) q47 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q25) q47) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage
                         (@Reidx.stage q1 q25) q47) q51) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62) q66 i)))))) (q8 (@Reidx.run q1 q25 (@Reidx.run (@Reidx.stage q1 q25) q47 (@Reidx.run
                         (@Reidx.stage (@Reidx.stage q1 q25) q47) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
                         (@Reidx.stage q1 q25) q47) q51) q62) q66 i)))))).K)) (q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62) q66 i))) (q67 i)).1.2 (@Sigma.mk (@Sigma (@Sigma
                         (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun
                         (ρ : PUnit.{1}) => Type) => Type) => ρ.1.2 → ρ.2) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) fun (ρ : @Sigma
                         (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Type) => ρ.1.2 → ρ.2) => ρ.1.1.2) (@Sigma.mk (@Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit
                         fun (ρ : Unit) => Type) => Type) (fun (ρ : @Sigma (@Sigma Unit fun (ρ : Unit) => Type) fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) => @Sigma.snd Unit (fun (ρ : Unit) => Type) (@Sigma.fst (@Sigma Unit fun
                         (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) → @Sigma.snd (@Sigma Unit fun (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) ρ) (@Sigma.mk (@Sigma Unit fun
                         (ρ : Unit) => Type) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Type) => Type) (@Sigma.mk Unit (fun (ρ : Unit) => Type) Unit.unit Nat) (Matrix (q2 (@Reidx.run q1 q25 (@Reidx.run (@Reidx.stage q1 q25) q47 (@Reidx.run
                         (@Reidx.stage (@Reidx.stage q1 q25) q47) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
                         (@Reidx.stage q1 q25) q47) q51) q62) q66 i)))))) (q2 (@Reidx.run q1 q25 (@Reidx.run (@Reidx.stage q1 q25) q47 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q25) q47) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage
                         (@Reidx.stage q1 q25) q47) q51) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62) q66 i)))))) (q8 (@Reidx.run q1 q25 (@Reidx.run (@Reidx.stage q1 q25) q47 (@Reidx.run
                         (@Reidx.stage (@Reidx.stage q1 q25) q47) q51 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
                         (@Reidx.stage q1 q25) q47) q51) q62) q66 i)))))).K)) (q63 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q25) q47) q51) q62) q66 i))) (q67 i)).2)) :) := (fun (q65 : NSA.Obj.El (fixed ℕ))
                       (q66 : Reidx q62.stage) (q67 : ShelfModel.Sample → ℕ) (q68 : Rep q66.stage q65 q67) => let q69 := (q65 % 2 ^ q50 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ)
                       (@Transfer.Prog.models_empty q66.stage) (@Transfer.tr_std q66.stage Type ℕ) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q2 (q25.run (q47.run (q51.run (q62.run (q66.run i))))))
                       (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q71 q66) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q2 (q25.run (q47.run (q51.run (q62.run (q66.run i)))))) q72
                       (Rep.reidx q71 q66) :); have q74 := (Rep.reidx (@Rep.reidx _ q10 _ _ _ (@Rep.reidx _ q10 _ _ _ (@Rep.reidx _ q10 _ _ _ (Rep.reidx q9 q25) q47) q51) q62) q66 :); have q75 := (Transfer.Prog.models_push _ (fun ρ =>
                       StationField) q10 _ q11 _ (fun i => q8 (q25.run (q47.run (q51.run (q62.run (q66.run i)))))) q73 q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q75 :);
                       have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q22 _ (fun i => Matrix (q2 (q25.run (q47.run (q51.run (q62.run (q66.run i)))))) (q2 (q25.run (q47.run (q51.run (q62.run (q66.run i)))))) (q8 (q25.run
                       (q47.run (q51.run (q62.run (q66.run i)))))).K) q70 q76 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q78 _ q61 _ (fun i => q63 (q66.run i)) q77 (@Rep.reidx _ q38 _ q61 q63 q64 q66) :);
                       have q80 := (@instModHy._proof_1 ℕ Nat.instMod q65 ((2 ^ q50 : (NSA.Obj.El (fixed ℕ))) :) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q65 _ q67 (@Transfer.Prog.models_empty q66.stage) q68 :);
                       have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q50) _ (@Transfer.Prog.models_push _ _ _ _ _ q50 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                       (@Transfer.Prog.models_empty q66.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ q50 _ (@Rep.reidx _ _ _ q50 q52 q53 q62) q66)) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                       ((2 ^ q50 : (NSA.Obj.El (fixed ℕ))) :) _ (fun i => Nat.cast (R := ℕ) 2 ^ q52 (q62.run (q66.run i)) :) q81 q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ q69 _ (fun i =>
                       q67 i % Nat.cast (R := ℕ) 2 ^ q52 (q62.run (q66.run i)) :) q79 (Transfer.Prog.rep_read _ _ _ _ _ q80 _ q83) :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q22 q61 q69) _ q84 :);
                       have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q22 q61 q65) _ (@Transfer.Prog.models_push _ _ _ _ _ q65 _ q67 q79 q68) :); (Transfer.tr_eq _ _ (ieval q61 q69)
                       (ieval q61 q65) _ _ q85 q86 :) :); have q89 := (Transfer.tr_all _ _ (fun i => ieval q61 (i % 2 ^ q50) = ieval q61 i :) (fun i i_1 => q63 i (i_1 % Nat.cast (R := ℕ) 2 ^ q52 (q62.run i)) = q63 i i_1 :)
                       (@Transfer.tr_std q62.stage Type ℕ) q88 :); have q115 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q12 q13 q25) q47) q51) q62 :); have q136 := (Rep.reidx (Rep.reidx
                       (Rep.reidx q30 q47) q51) q62 :); have q156 : (∀ (q90 : NSA.Obj.El (fixed ℕ)), ∀ (q91 : Reidx q62.stage), ∀ (q92 : ShelfModel.Sample → ℕ), (Rep q91.stage q90 q92) → @Transfer.Tr q91.stage (Params.OK q5
                                                          (ieval q61 q90) ∧ Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q113 (Transfer.Prog.push Unit
                                                          (fun ρ => ℝ) q113 Transfer.Prog.empty (Params.ht q5 (ieval q61 q90))) q152)) (fun (i : ShelfModel.Sample) => @And (@Integral (@StationField.K (@Sigma.snd (PUnit.{1}) (fun x =>
                                                          StationField) (@Sigma.fst ((_ : PUnit.{1}) × StationField) (fun x => Type) (@Sigma.fst ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun x => Type) (@Sigma.fst
                                                          ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.fst.snd ρ.snd ρ.fst.fst.snd.K) (⟨⟨⟨⟨PUnit.unit, q8 (q25.run (q47.run (q51.run (q62.run
                                                          (q91.run i)))))⟩, q2 (q25.run (q47.run (q51.run (q62.run (q91.run i)))))⟩, q2 (q25.run (q47.run (q51.run (q62.run (q91.run i)))))⟩, q63 (q91.run i) (q92 i)⟩)))))) (@Sigma.snd
                                                          ((_ : PUnit.{1}) × StationField) (fun x => Type) (@Sigma.fst ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun x => Type) (@Sigma.fst
                                                          ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.fst.snd ρ.snd ρ.fst.fst.snd.K) (⟨⟨⟨⟨PUnit.unit, q8 (q25.run (q47.run (q51.run (q62.run
                                                          (q91.run i)))))⟩, q2 (q25.run (q47.run (q51.run (q62.run (q91.run i)))))⟩, q2 (q25.run (q47.run (q51.run (q62.run (q91.run i)))))⟩, q63 (q91.run i) (q92 i)⟩)))) (@Sigma.snd
                                                          ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun x => Type) (@Sigma.fst ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.fst.snd ρ.snd ρ.fst.fst.snd.K)
                                                          (⟨⟨⟨⟨PUnit.unit, q8 (q25.run (q47.run (q51.run (q62.run (q91.run i)))))⟩, q2 (q25.run (q47.run (q51.run (q62.run (q91.run i)))))⟩, q2 (q25.run (q47.run (q51.run (q62.run
                                                          (q91.run i)))))⟩, q63 (q91.run i) (q92 i)⟩))) _ (@Sigma.snd ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.fst.snd ρ.snd ρ.fst.fst.snd.K)
                                                          (⟨⟨⟨⟨PUnit.unit, q8 (q25.run (q47.run (q51.run (q62.run (q91.run i)))))⟩, q2 (q25.run (q47.run (q51.run (q62.run (q91.run i)))))⟩, q2 (q25.run (q47.run (q51.run (q62.run
                                                          (q91.run i)))))⟩, q63 (q91.run i) (q92 i)⟩))) (@LE.le ℝ _ (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), rowHt (q63 (q91.run i) (q92 i)) / Nat.cast
                                                          (R := ℝ) (q12 (q25.run (q47.run (q51.run (q62.run (q91.run i))))))⟩, (⨆ i_1, rowHt (q26 (q47.run (q51.run (q62.run (q91.run i)))) i_1)) / Nat.cast (R := ℝ) (q12 (q25.run (q47.run
                                                          (q51.run (q62.run (q91.run i)))))) + (Nat.cast (R := ℝ) (q29 (q47.run (q51.run (q62.run (q91.run i))))) - Nat.cast (R := ℝ) (q52 (q62.run (q91.run i)))) * (Nat.cast (R := ℝ) (q29
                                                          (q47.run (q51.run (q62.run (q91.run i))))) + 1)⁻¹⟩))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), rowHt (q63 (q91.run i) (q92 i)) / Nat.cast (R := ℝ) (q12 (q25.run (q47.run
                                                          (q51.run (q62.run (q91.run i))))))⟩, (⨆ i_1, rowHt (q26 (q47.run (q51.run (q62.run (q91.run i)))) i_1)) / Nat.cast (R := ℝ) (q12 (q25.run (q47.run (q51.run (q62.run
                                                          (q91.run i)))))) + (Nat.cast (R := ℝ) (q29 (q47.run (q51.run (q62.run (q91.run i))))) - Nat.cast (R := ℝ) (q52 (q62.run (q91.run i)))) * (Nat.cast (R := ℝ) (q29 (q47.run (q51.run
                                                          (q62.run (q91.run i))))) + 1)⁻¹⟩))))) := (fun (q90 : NSA.Obj.El (fixed ℕ)) (q91 : Reidx q62.stage) (q92 : ShelfModel.Sample → ℕ) (q93 : Rep q91.stage q90 q92) =>
                       have q94 := (Rep.reidx (@Rep.reidx _ q10 _ _ _ (@Rep.reidx _ q10 _ _ _ (@Rep.reidx _ q10 _ _ _ (Rep.reidx q9 q25) q47) q51) q62) q91 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ q11 _
                       (fun i => q8 (q25.run (q47.run (q51.run (q62.run (q91.run i)))))) (@Transfer.Prog.models_empty q91.stage) q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q2 (q25.run (q47.run
                       (q51.run (q62.run (q91.run i)))))) q95 (@Rep.reidx _ q4 _ _ _ q71 q91) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q2 (q25.run (q47.run (q51.run (q62.run (q91.run i)))))) q96
                       (@Rep.reidx _ q4 _ _ _ q71 q91) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) (@Transfer.Prog.models_empty q91.stage) (@Transfer.tr_std q91.stage Type ℕ) :);
                       have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q2 (q25.run (q47.run (q51.run (q62.run (q91.run i)))))) (@Transfer.Prog.models_empty q91.stage) (@Rep.reidx _ q4 _ _ _ q71 q91) :);
                       have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q2 (q25.run (q47.run (q51.run (q62.run (q91.run i)))))) q99 (Rep.reidx q71 q91) :); have q101 := (Transfer.Prog.models_push _ (fun ρ =>
                       StationField) q10 _ q11 _ (fun i => q8 (q25.run (q47.run (q51.run (q62.run (q91.run i)))))) q100 q94 :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q101 :);
                       have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q22 _ (fun i => Matrix (q2 (q25.run (q47.run (q51.run (q62.run (q91.run i)))))) (q2 (q25.run (q47.run (q51.run (q62.run (q91.run i)))))) (q8 (q25.run
                       (q47.run (q51.run (q62.run (q91.run i)))))).K) q98 q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q78 _ q61 _ (fun i => q63 (q91.run i)) q103 (@Rep.reidx _ q38 _ q61 q63 q64 q91) :);
                       have q105 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ q90 _ q92 q104 q93 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q22 q61 q90) _ q105 :);
                       let q107 := (ieval q61 q90 :); have q108 := (@Transfer.Prog.models_push q91.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (NF.mat q11 q7 q7) (Transfer.Prog.push
                       ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                       StationField) q10 Transfer.Prog.empty q11) q7) q7) q107 (fun i => ⟨⟨⟨PUnit.unit, q8 (q25.run (q47.run (q51.run (q62.run (q91.run i)))))⟩, q2 (q25.run (q47.run (q51.run (q62.run (q91.run i)))))⟩, q2 (q25.run (q47.run
                       (q51.run (q62.run (q91.run i)))))⟩) (fun i => q63 (q91.run i) (q92 i)) q97 q106 :); have q109 := (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q108 :);
                       have q111 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.ht q107) q110 :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.ht._proof_1 q11 q7 q7 q107) _ q108 :);
                       have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q113 _ (NF.ht q107) _ (fun i => rowHt (q63 (q91.run i) (q92 i))) (@Transfer.Prog.models_empty q91.stage) q112 :); have q116 := (Transfer.Prog.models_push _
                       (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => q12 (q25.run (q47.run (q51.run (q62.run (q91.run i)))))) (@Transfer.Prog.models_empty q91.stage) (Rep.reidx q115 q91) :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _
                       (@hnatCast._proof_1 ℝ Real.instNatCast q14) _ q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q113 _ q110 _ (fun i => Nat.cast (R := ℝ) (q12 (q25.run (q47.run (q51.run (q62.run
                       (q91.run i))))))) q114 q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q113 _ (Params.ht q5 q107) _ (fun i => rowHt (q63 (q91.run i) (q92 i)) / Nat.cast (R := ℝ) (q12 (q25.run (q47.run (q51.run
                       (q62.run (q91.run i))))))) (@Transfer.Prog.models_empty q91.stage) (Transfer.Prog.rep_read _ _ _ _ _ q111 _ q118) :); have q128 := (Rep.reidx (@Rep.reidx _ q28 _ A _ (@Rep.reidx _ q28 _ A _
                       (@Rep.reidx _ q28 _ A q26 q27 q47) q51) q62) q91 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ q5.k _ (fun i => q8 (q25.run (q47.run (q51.run (q62.run (q91.run i))))))
                       (@Transfer.Prog.models_empty q91.stage) q94 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q6.L _ (fun i => q2 (q25.run (q47.run (q51.run (q62.run (q91.run i)))))) q129 (Rep.reidx q71 q91) :);
                       have q131 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) q28 _ A _ (fun i => q26 (q47.run (q51.run (q62.run (q91.run i))))) q130 q128 :); have q132 := (Transfer.Prog.models_push _
                       (fun ρ => ℝ) q113 _ q126 _ (fun i => ⨆ i_1, rowHt (q26 (q47.run (q51.run (q62.run (q91.run i)))) i_1)) (@Transfer.Prog.models_empty q91.stage) (Transfer.Prog.rep_read _ _ _ _ _ q125 _ q131) :);
                       have q133 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q113 _ q110 _ (fun i => Nat.cast (R := ℝ) (q12 (q25.run (q47.run (q51.run (q62.run (q91.run i))))))) q132 q117 :); have q134 := (Transfer.Prog.models_push _
                       (fun ρ => ℝ) q113 _ q120 _ (fun i => (⨆ i_1, rowHt (q26 (q47.run (q51.run (q62.run (q91.run i)))) i_1)) / Nat.cast (R := ℝ) (q12 (q25.run (q47.run (q51.run (q62.run (q91.run i)))))))
                       (@Transfer.Prog.models_empty q91.stage) (Transfer.Prog.rep_read _ _ _ _ _ q127 _ q133) :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q29 (q47.run (q51.run (q62.run
                       (q91.run i))))) (@Transfer.Prog.models_empty q91.stage) (Rep.reidx q136 q91) :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast k) _ q137 :);
                       have q139 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q113 _ (hnatCast (α := ℝ) k) _ (fun i => Nat.cast (R := ℝ) (q29 (q47.run (q51.run (q62.run (q91.run i)))))) (@Transfer.Prog.models_empty q91.stage) q138 :);
                       have q140 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q50 _ (fun i => q52 (q62.run (q91.run i))) (@Transfer.Prog.models_empty q91.stage) (Rep.reidx (Rep.reidx q53 q62) q91) :);
                       have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q50) _ q140 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q113 _ (hnatCast (α := ℝ) q50) _ (fun i => Nat.cast (R := ℝ)
                       (q52 (q62.run (q91.run i)))) q139 q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q113 _ q121 _ (fun i => Nat.cast (R := ℝ) (q29 (q47.run (q51.run (q62.run (q91.run i))))) - Nat.cast (R := ℝ) (q52
                       (q62.run (q91.run i)))) (@Transfer.Prog.models_empty q91.stage) (Transfer.Prog.rep_read _ _ _ _ _ q135 _ q142) :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ q144 _
                       (@Transfer.Prog.models_push _ _ _ q113 _ _ _ _ q139 (@Transfer.tr_std _ ℝ _)) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q113 _ q122 _ (fun i => Nat.cast (R := ℝ) (q29 (q47.run (q51.run (q62.run
                       (q91.run i))))) + 1) (@Transfer.Prog.models_empty q91.stage) q145 :); have q147 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv q122) _ q146 :); have q148 := (Transfer.Prog.models_push _
                       (fun ρ => ℝ) q113 _ q123 _ (fun i => (Nat.cast (R := ℝ) (q29 (q47.run (q51.run (q62.run (q91.run i))))) + 1)⁻¹) q143 q147 :); have q149 := (Transfer.Prog.rep_read _ _ _ _ _
                       (@instMulHy._proof_1 ℝ Real.instMul q121 q123) _ q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q113 _ q124 _ (fun i => (Nat.cast (R := ℝ) (q29 (q47.run (q51.run (q62.run (q91.run i))))) - Nat.cast
                       (R := ℝ) (q52 (q62.run (q91.run i)))) * (Nat.cast (R := ℝ) (q29 (q47.run (q51.run (q62.run (q91.run i))))) + 1)⁻¹) q134 q149 :); have q151 := (Transfer.Prog.rep_read _ _ _ _ _
                       (@instAddHy._proof_1 ℝ Real.instAdd q120 q124) _ q150 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q113 _ q152 _ (fun i => (⨆ i_1, rowHt (q26 (q47.run (q51.run (q62.run (q91.run i)))) i_1)) / Nat.cast
                       (R := ℝ) (q12 (q25.run (q47.run (q51.run (q62.run (q91.run i)))))) + (Nat.cast (R := ℝ) (q29 (q47.run (q51.run (q62.run (q91.run i))))) - Nat.cast (R := ℝ) (q52 (q62.run (q91.run i)))) * (Nat.cast (R := ℝ) (q29
                       (q47.run (q51.run (q62.run (q91.run i))))) + 1)⁻¹) q119 q151 :); have q154 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q153 :); (Transfer.tr_and (Params.OK q5 q107) _ _ _ q109 q154 :) :);
                       have q157 := (Transfer.tr_all _ _ (fun i => Params.Calm q5 q152 (ieval q61 i)) (fun i i_1 => Integral (q63 i i_1) ∧ rowHt (q63 i i_1) / Nat.cast (R := ℝ) (q12 (q25.run (q47.run (q51.run (q62.run i))))) ≤ (⨆ i_2, rowHt
                       (q26 (q47.run (q51.run (q62.run i))) i_2)) / Nat.cast (R := ℝ) (q12 (q25.run (q47.run (q51.run (q62.run i))))) + (Nat.cast (R := ℝ) (q29 (q47.run (q51.run (q62.run i)))) - Nat.cast (R := ℝ) (q52
                       (q62.run i))) * (Nat.cast (R := ℝ) (q29 (q47.run (q51.run (q62.run i)))) + 1)⁻¹) (@Transfer.tr_std q62.stage Type ℕ) q156 :); have q158 := (Transfer.tr_and (Params.Beat q5 q50 q61)
                       (Params.CalmReel q5 q152 q61) _ _ q89 q157 :); have q159 := (@ieval._proof_1 q38 (fixed Prop) (ieval q45 q50) q61 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ)
                       (@Transfer.Prog.models_empty q62.stage) (@Transfer.tr_std q62.stage Type ℕ) :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q2 (q25.run (q47.run (q51.run (q62.run i)))))
                       (@Transfer.Prog.models_empty q62.stage) q71 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q7 _ (fun i => q2 (q25.run (q47.run (q51.run (q62.run i))))) q161 q71 :); have q163 := (Rep.reidx
                       (@Rep.reidx _ q10 _ _ _ (@Rep.reidx _ q10 _ _ _ (Rep.reidx q9 q25) q47) q51) q62 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => StationField) q10 _ q11 _ (fun i => q8 (q25.run (q47.run (q51.run
                       (q62.run i))))) q162 q163 :); have q165 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q164 :); have q166 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q22 _ (fun i => Matrix (q2
                       (q25.run (q47.run (q51.run (q62.run i))))) (q2 (q25.run (q47.run (q51.run (q62.run i))))) (q8 (q25.run (q47.run (q51.run (q62.run i))))).K) q160 q165 :); have q167 := (Transfer.Prog.rep_readType _ (fun ρ =>
                       ρ.1.2 → ρ.2) _ _ q166 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q38 _ (fun i => ℕ → Matrix (q2 (q25.run (q47.run (q51.run (q62.run i))))) (q2 (q25.run (q47.run (q51.run (q62.run i))))) (q8
                       (q25.run (q47.run (q51.run (q62.run i))))).K) (@Transfer.Prog.models_empty q62.stage) q167 :); have q169 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q168
                       (@Transfer.tr_std q62.stage Type Prop) :); have q170 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i => (ℕ → Matrix (q2 (q25.run (q47.run (q51.run (q62.run i))))) (q2 (q25.run (q47.run (q51.run
                       (q62.run i))))) (q8 (q25.run (q47.run (q51.run (q62.run i))))).K) → Prop) q160 (@Transfer.Prog.rep_readType _ _ _ _ _ q169) :); have q171 := (Rep.reidx (@Rep.reidx _ q46 _ q45 q48 q49 q51) q62 :);
                       have q172 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q46 _ q45 _ (fun i => q48 (q51.run (q62.run i))) q170 q171 :); have q173 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed ℕ) _ q50 _ (fun i =>
                       q52 (q62.run i)) q172 (Rep.reidx q53 q62) :); have q174 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (fixed ℕ) q42 q45 q50) _ q173 :); have q175 := (@Transfer.Prog.models_push q62.stage
                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q38 (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                       Type) q4 Transfer.Prog.empty q38) (fixed Prop)) (ieval q45 q50) (fun i => ⟨⟨PUnit.unit, ℕ → Matrix (q2 (q25.run (q47.run (q51.run (q62.run i))))) (q2 (q25.run (q47.run (q51.run (q62.run i))))) (q8 (q25.run (q47.run
                       (q51.run (q62.run i))))).K⟩, Prop⟩) (fun i => q48 (q51.run (q62.run i)) (q52 (q62.run i))) q169 q174 :); have q176 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q38 _ q61 _ q63 q175 q64 :);
                       have q177 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval (ieval q45 q50) q61) _ (fun i => q48 (q51.run (q62.run i)) (q52 (q62.run i)) (q63 i)) (@Transfer.Prog.models_empty q62.stage)
                       (Transfer.Prog.rep_read _ _ _ _ _ q159 _ q176) :); have q178 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q177 :); (Transfer.tr_iff _ (q61 ∈ ieval q45 q50) _ _ q158 q178 :) :); (Transfer.tr_all q38 _ (fun a =>
                       Params.Beat q5 q50 a ∧ Params.CalmReel q5 q152 a ↔ a ∈ ieval q45 q50) (fun i a => ((∀ (i_1 : ℕ), a (i_1 % Nat.cast (R := ℕ) 2 ^ q52 i) = a i_1) ∧ ∀ (i_1 : ℕ), Integral (a i_1) ∧ rowHt (a i_1) / Nat.cast (R := ℝ) (q12
                       (q25.run (q47.run (q51.run i)))) ≤ (⨆ i_2, rowHt (q26 (q47.run (q51.run i)) i_2)) / Nat.cast (R := ℝ) (q12 (q25.run (q47.run (q51.run i)))) + (Nat.cast (R := ℝ) (q29 (q47.run (q51.run i))) - Nat.cast (R := ℝ)
                       (q52 i)) * (Nat.cast (R := ℝ) (q29 (q47.run (q51.run i))) + 1)⁻¹) ↔ q48 (q51.run i) (q52 i) a :) q60 q180 :) :); (Transfer.tr_all _ _ (fun j => ∀ (a : NSA.Obj.El q38), Params.Beat q5 j a ∧ Params.CalmReel q5
                       (toll q120 k j) a ↔ a ∈ ieval q45 j) (fun i j => ∀ (a : ℕ → Matrix (q2 (q25.run (q47.run i))) (q2 (q25.run (q47.run i))) (q8 (q25.run (q47.run i))).K), ((∀ (i_1 : ℕ), a (i_1 % Nat.cast
                       (R := ℕ) 2 ^ j) = a i_1) ∧ ∀ (i_1 : ℕ), Integral (a i_1) ∧ rowHt (a i_1) / Nat.cast (R := ℝ) (q12 (q25.run (q47.run i))) ≤ (⨆ i_2, rowHt (q26 (q47.run i) i_2)) / Nat.cast (R := ℝ) (q12 (q25.run
                       (q47.run i))) + (Nat.cast (R := ℝ) (q29 (q47.run i)) - Nat.cast (R := ℝ) j) * (Nat.cast (R := ℝ) (q29 (q47.run i)) + 1)⁻¹) ↔ q48 i j a :) (@Transfer.tr_std q47.stage Type ℕ) q182 :) :);
                       have q185 := (Transfer.tr_ex q46 _ (fun p => ∀ (j : NSA.Obj.El (fixed ℕ)) (a : NSA.Obj.El q38), Params.Beat q5 j a ∧ Params.CalmReel q5 (toll q120 k j) a ↔ a ∈ ieval p j) ((fun i p => ∀ (j : ℕ) (a : ℕ → Matrix (q2
                       (q25.run i)) (q2 (q25.run i)) (q8 (q25.run i)).K), ((∀ (i_1 : ℕ), a (i_1 % Nat.cast (R := ℕ) 2 ^ j) = a i_1) ∧ ∀ (i_1 : ℕ), Integral (a i_1) ∧ rowHt (a i_1) / Nat.cast (R := ℝ) (q12 (q25.run i)) ≤ (⨆ i_2, rowHt
                       (q26 i i_2)) / Nat.cast (R := ℝ) (q12 (q25.run i)) + (Nat.cast (R := ℝ) (q29 i) - Nat.cast (R := ℝ) j) * (Nat.cast (R := ℝ) (q29 i) + 1)⁻¹) ↔ p j a : ((i : ShelfModel.Sample) → (ℕ → (ℕ → Matrix (q2 (q25.run i)) (q2
                       (q25.run i)) (q8 (q25.run i)).K) → Prop) → Prop)) :) q44 q184 :); have q188 := (fun (q186 : ShelfModel.Sample) => @q0 (q2 (q25.run q186)) (q8 (q25.run q186)) (q12 (q25.run q186)) (q26 q186) (q29 q186) :);
                       (Transfer.doneBase q25.stage _ (Transfer.finish _ _ q185 q188) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25.stage Type ℕ) q190 :) :); (Transfer.discharge _ _ q28 _ _ q24 q192 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q193 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q195 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q197 :)
                     exact Transfer.doneClose _ _ q199); clear k r fit preserve A o c calm beat eq ok next en; intro capture capture capture A k); exact ⟨_,fun _ _ => Iff.rfl⟩
    rw [show ok = fun j a => a ∈ p j by funext j a; exact propext (e j a)]
    exact fun I =>
            plot_fun fun J r x a =>
              plot_fun fun J_1 r x_1 a =>
                Plot.app (legal_truth J_1)
                  (Plot.app
                    (Plot.app
                      (Plot.app (Plot.app (legal_ieval J_1) (legal_auto (Params.Reel z.toParams) J_1))
                        (legal_auto (fixed Prop) J_1))
                      (Plot.app (legal_ieval_const p J_1)
                        (Plot.app (Plot.asLegal ‹Plot x› J_1)
                          (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))
                    ‹Plot x_1›)
  have : Flat (z.X s) := m.flat hs.mu
  rw [← eq]
  refine Polar.stable (lop := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plates.legal_br z J) (legal_auto s J)) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (ℕ → Matrix ρ.2 ρ.2 ρ.1.2.K)) × (Gal(ρ.1.1.2.K/ℚ) → ℕ)) (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.2.K) (fun ρ σ => ρ.1.2 (ρ.2 σ)) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (ℕ → Matrix ρ.2 ρ.2 ρ.1.2.K)) (fun ρ => Gal(ρ.1.1.2.K/ℚ) → ℕ) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => ℕ → Matrix ρ.2 ρ.2 ρ.1.2.K) (legal_auto
    (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.toAmbient.1) z.toSettings.12) J) ‹Plot x›)
    (legal_auto f J)))) r _ ok (fun b => z.br s (f.read b)) next ?_ ?_ a
    ⟨beat,by simpa [toll]⟩ lok
  · intro b p
    rw [f.flat b p.1]
    exact heard.ver h hs (p.2 0).1
      (by (set_option backward.isDefEq.respectTransparency false in
           let q2 := z.toParams
           let q3 := Params.ht q2 (ieval b 0)
           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
           let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
           let q6 := Tropic.Step.two q5
           let q7 := q2.toSettings
           let q8 := Scale.v q7.G
           let q9 := Tropic.Step.one q5
           have q10 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q8 q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
           have q11 := Tropic.Step.cmp_link q5 (Scale.v q7.sharp) q8 q9 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
           have q25 := fun (q12 : ShelfModel.Stage) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q12) (@Transfer.tr_std q12 ℕ 0) :); have q23 := (fun
             (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q12 k q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q13 q15 q14 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :);
             have q21 := (fun (q18 : ShelfModel.Sample) => have q20 := (fun (q19 : ¬0 ≤ q13 q18) => (by linarith : False) :); (Decidable.byContradiction q20 :) :); (Transfer.doneBase q12 _ (Transfer.finish _ _ q17 q21) :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℕ) q23 :)
           let q27 := toll (Params.htB q2 A) k 0
           let q28 := Tropic.Op.sub q5 q3 q27
           have q29 := @Iff.mp _ (Tropic.Good q5 true true q28) (Tropic.Op.leSub q5 q3 q27) (And.right (And.right p 0))
           let q30 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q3) (Tropic.fork q5 2 (fun h => q27) fun h => q28) }
           have q31 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q5 q30 3 q28 7 rfl rfl) q29
           let q36 := Scale.v (Params.d q2)
           have q44 := Tropic.checked q5 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
           have q46 := fun (q1 : ¬Scale.Mod (Params.d q2) q3) => have q37 := (fun (q34 : Tropic.Good q5 true true q3) => have q35 := (Tropic.Step.sign_zero q5 q3 (Params.ht_nonneg q2 (ieval b 0)) q34 :);
             (Tropic.Step.cmp_z q5 q36 q3 q9 q1 q35 :) :); have q39 := (fun (q26 : ¬Tropic.Promo q5 true q3 q27) => have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
             (@Tropic.Lin.ofNotPromo q5 _ q3 _ q27 _ (@Tropic.spot_intro q5 _ 2 q27 7 rfl rfl) q26) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q31 :); have q33 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q3 _
             (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) q27 _ (@Tropic.spot_intro q5 _ 2 q27 7 rfl rfl) q3 _ (@Tropic.spot_intro q5 _ 1 q3 7 rfl rfl) (@Tropic.Op.subRow q5 q3 q27))) _ q32 :);
             (Tropic.Lin.finish q5 q30 true q3 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot
             (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q33 0
             (@Tropic.checked q5 q30 _ 7 rfl rfl) q37 :) :); have q40 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q39) :); have q41 := (Tropic.Step.cmp_link _ q6 _ _ q40 (Tropic.Step.cmp_z q5 q36 q3 q9 q1) :);
             have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q30 2 q27 7 rfl rfl) _ _ (Tropic.spot_intro q5 q30 0 q9 7 rfl rfl) (toll_mod c (Transfer.doneClose _ _ q25)) q41 (Tropic.Mag.rootMark q5 q36) :);
             have q43 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q30 1 q3 7 rfl rfl) _ _ (Tropic.spot_intro q5 q30 2 q27 7 rfl rfl) q40 (Tropic.Step.cmp_z q5 q36 q3 q9 q1) (Tropic.Mag.twoMark q5 q36) :);
             have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q30 0 q9 7 rfl rfl) _ _ (Tropic.spot_intro q5 q30 1 q3 7 rfl rfl) q1 q11 _ (Tropic.Mag.plus _ _ _ _ q42 _ q43) q44 :); (Tropic.Mag.finish _ _ q45 :)
           exact Classical.byContradiction q46))
  · intro j b e p
    simp only [en]
    refine ⟨fun i => ⟨Params.Ribbon.beat_wind _ _ _, p.2.wind _ _
      (toll_step (Runner.mod_val i r.samples_mod) r.mod _ _)⟩,
      phrase r.samples_mod f hs j b p.1 (preserve j e) p.2 (toll_mod c (hnat_lt.mp e))⟩

set_option maxHeartbeats 4000000 in
/-- Clear denominator. -/
lemma stable_br {A} (cheap : z.CheapB A) :
    (z.br s A).image (m.reach U s.mu) ≤ m.reach U s.mu := by
  obtain ⟨b,b0,w,o,g,p⟩ := z.clearB A
  have bb := z.ok_scalar w
  have t : z.d.Mod (z.ht (z.scalar b)) := by (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := z.toParams
                                              let q3 := Params.ht q2 (Params.scalar q2 b)
                                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                              let q6 := Tropic.Step.two q5
                                              let q7 := q2.toSettings
                                              let q8 := Scale.v q7.G
                                              let q9 := Tropic.Step.one q5
                                              have q10 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q8 q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                              let q11 := Scale.v q7.sharp
                                              have q12 := Tropic.Step.cmp_link q5 q11 q8 q9 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q10)
                                              let q14 := Params.priceB q2 A
                                              let q15 : (Hy ℝ) := hnatCast q7.n
                                              let q16 := NF.home b / q15
                                              let q17 := Tropic.Op.sub q5 q3 q16
                                              let q18 := 1 / q15
                                              let q19 := Tropic.Op.inv q5 q15
                                              let q20 := Tropic.Op.sub q5 q16 (q14 + q18)
                                              let q21 : (Hy ℝ) := hnatCast q7.T
                                              let q22 := q21 ^ 4
                                              let q23 : (Tropic.Basis q5) := { base := 27, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q3) fun h => q14)) (Tropic.fork q5 3 (fun h =>
                                                                                 q17) (Tropic.fork q5 4 (fun h => q16) fun h => q18))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q19) (Tropic.fork q5 7 (fun h => q14 + q18) fun h => q20))
                                                (Tropic.fork q5 9 (fun h => q22) (Tropic.fork q5 10 (fun h => q15) fun h => q21))) }
                                              have q24 := Tropic.Op.scaleMul _ _ _ q18 _ _ (Tropic.Op.divRow q5 q9 q15) (Tropic.Op.oneRow q5)
                                              have q25 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q23 5 q18 27 rfl rfl) _ _ (Tropic.spot_intro q5 q23 6 q19 27 rfl rfl) _ _ q24
                                              have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 27 rfl rfl) q3 _
                                                (@Tropic.spot_intro q5 _ 1 q3 27 rfl rfl) (@Tropic.Op.subRow q5 q3 _)) _ (Tropic.Lin.rzNeg _ _ _ q25)
                                              have q27 := Tropic.Lin.rzPlus _ _ _ q26 _ (@Tropic.Lin.rzPlus q5 q23 _ (@Tropic.Lin.radd q5 q23 q14 _ (@Tropic.spot_intro q5 q23 2 q14 27 rfl rfl) q18 _
                                                (Tropic.spot_intro q5 q23 5 q18 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q23 7 _ 27 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q23 q20 _ (@Tropic.spot_intro q5 q23 8 q20 27 rfl rfl) _ _
                                                (@Tropic.spot_intro q5 q23 7 _ 27 rfl rfl) q16 _ (@Tropic.spot_intro q5 q23 4 q16 27 rfl rfl) (@Tropic.Op.subRow q5 q16 _)))
                                              have q30 := @Iff.mp _ (¬Tropic.Cmp q5 q11 q21 q9) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q7))
                                              have q32 := fun (q29 : Tropic.Good q5 false false q22) => have q31 := (@Iff.mp (Tropic.Good q5 false false q22) (Tropic.Good q5 false false q21)
                                                (Tropic.Step.pow_zero_link q5 q21 q22 3 rfl) q29 :); (Tropic.Step.cmp_z _ _ _ _ q30 q31 :)
                                              have q33 := Tropic.Mag.ofOne q5 q23 (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.spot_intro q5 q23 0 q9 27 rfl rfl)
                                              have q34 := Tropic.Mag.ofUnit q5 q23 q11 (Tropic.Pack.spot (Nat.pow 27 0)) q33
                                              have q35 := Tropic.Mag.times q5 q23 q11 (Tropic.Pack.spot (Nat.pow 27 0)) q34 5
                                              have q36 := @Iff.mp _ (¬Tropic.Cmp q5 q11 q15 q22) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q7))
                                              have q37 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q23 10 q15 27 rfl rfl) _ _ (Tropic.spot_intro q5 q23 6 q19 27 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q36)
                                              have q38 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q37)
                                              have q40 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q23 11 q21 27 rfl rfl) _ _ (Tropic.spot_intro q5 q23 9 q22 27 rfl rfl) _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q22)
                                                (Tropic.Step.cmp_z _ _ _ _ q30)
                                              have q41 := Tropic.Mag.negUnit q5 q23 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 11)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) q40
                                              have q44 := Tropic.Mag.ofUnit q5 q23 q11 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 11)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) q41
                                              have q46 := Tropic.checked q5 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 5) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))
                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                (Tropic.Pack.spot (Nat.pow 27 11)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))))))) 27 rfl rfl
                                              have q51 := @Iff.mp _ (Tropic.Good q5 true true q17) (Tropic.Op.leSub q5 q3 q16) (Params.ht_scalar q2 b)
                                              have q52 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q5 q23 3 q17 27 rfl rfl) q51
                                              have q54 := @Iff.mp _ (Tropic.Good q5 true true q20) (@Tropic.Op.leSub q5 q16 _) g
                                              have q55 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q5 q23 8 q20 27 rfl rfl) q54
                                              let q60 := Scale.v (Params.d q2)
                                              have q67 := Tropic.checked q5 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 27 1)))))) 27 rfl rfl
                                              have q69 := fun (q1 : ¬Scale.Mod (Params.d q2) q3) => have q39 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q5 q23 q11 _ q9 _ (Tropic.spot_intro q5 q23 0 q9 27 rfl rfl) q3 _
                                                (@Tropic.spot_intro q5 q23 1 q3 27 rfl rfl) q1 q12) _ q38 :); have q48 := (fun (q28 : Tropic.Cmp q5 q6 q3 q19) => have q42 := (Tropic.Mag.weak _ _ _ _ _ _
                                                (Tropic.spot_intro q5 q23 1 q3 27 rfl rfl) _ _ (Tropic.spot_intro q5 q23 6 q19 27 rfl rfl) q28 (@Tropic.Step.cmp_z q5 _ q3 q9 q1) (Tropic.Mag.twoMark q5 q11) :);
                                                have q43 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q23 q11 _ (@Tropic.Mag.strong q5 q23 q11 q11 q9 _ (Tropic.spot_intro q5 q23 0 q9 27 rfl rfl) q21 _
                                                (Tropic.spot_intro q5 q23 11 q21 27 rfl rfl) q30 q12) 4) _ q42 :); have q45 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q35 _ q39) _ (Tropic.Mag.plus _ _ _ _ q44 _ q43) :);
                                                have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 9 q22 27 rfl rfl) _ _ (Tropic.spot_intro q5 q23 10 q15 27 rfl rfl) q36 q32 _ q45 q46 :);
                                                (Tropic.Mag.finish _ _ q47 :) :); have q49 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q23 6 q19 27 rfl rfl) q48 :); have q50 := (Tropic.Lin.plus q5 q23 true q3
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 27 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 6)) 1)))))
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))))
                                                (Tropic.Lin.ofZero _ _ true q3 _ q27) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q49 :); have q61 := (fun (q58 : Tropic.Good q5 true true q3) =>
                                                have q59 := (Tropic.Step.sign_zero q5 q3 (@Params.ht_nonneg q2 _) q58 :); (Tropic.Step.cmp_z q5 q60 q3 q9 q1 q59 :) :); have q63 := (fun (q13 : ¬Tropic.Cmp q5 q6 q3 q14) =>
                                                have q53 := (Tropic.Lin.ofSmall q5 q23 true q3 true q14 (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q5 q23 2 q14 27 rfl rfl) q13 :); have q56 := (Tropic.Lin.plus q5 q23 true q3
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) q53 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q55 :); have q57 := (Tropic.Lin.plus q5 q23 true q3 (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 27 3))) q52 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) q56 :);
                                                (Tropic.Lin.finish q5 q23 true q3 true (Tropic.Pack.spot (Nat.pow 27 1)) (@Tropic.spot_intro q5 _ 1 q3 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.swap
                                                (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 6)) 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))
                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 27 8)))))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q57) 0 (@Tropic.checked q5 q23 _ 27 rfl rfl) q61 :) :); have q64 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q63)
                                                (Tropic.Step.cmp_z q5 q60 q3 q9 q1) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 2 q14 27 rfl rfl) _ _ (Tropic.spot_intro q5 q23 0 q9 27 rfl rfl) cheap q64
                                                (Tropic.Mag.rootMark q5 q60) :); have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 1 q3 27 rfl rfl) _ _ (Tropic.spot_intro q5 q23 2 q14 27 rfl rfl)
                                                (Classical.byContradiction q63) (Tropic.Step.cmp_z q5 q60 q3 q9 q1) (Tropic.Mag.twoMark q5 q60) :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q9 27 rfl rfl) _ _
                                                (Tropic.spot_intro q5 q23 1 q3 27 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q65 _ q66) q67 :); (Tropic.Mag.finish _ _ q68 :)
                                              exact Classical.byContradiction q69)
  have c : z.Cheap (z.scalar b) := by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := z.toParams
                                       let q3 := Params.scalar q2 b
                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                       let q6 := Tropic.Step.two q5
                                       let q7 := q2.toSettings
                                       let q8 := Scale.v q7.G
                                       let q9 := Tropic.Step.one q5
                                       have q10 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q8 q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                       have q11 := Tropic.Step.cmp_link q5 (Scale.v q7.sharp) q8 q9 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q10)
                                       let q13 := Params.price q2 q3
                                       let q14 := Params.ht q2 q3
                                       let q15 := Tropic.Op.sub q5 q13 q14
                                       let q16 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q13) (Tropic.fork q5 2 (fun h => q14) fun h => q15) }
                                       have q18 := @Iff.mp _ (Tropic.Good q5 true true q15) (Tropic.Op.leSub q5 q13 q14) (Params.price_le _ bb)
                                       have q19 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q5 q16 3 q15 7 rfl rfl) q18
                                       let q24 := Scale.v (Params.d q2)
                                       have q31 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 7 1)))))) 7 rfl rfl
                                       have q33 := fun (q1 : ¬Params.Cheap q2 q3) => have q25 := (fun (q22 : Tropic.Good q5 true true q13) => have q23 := (Tropic.Step.sign_zero q5 q13 (Params.price_nonneg q2 q3) q22 :);
                                         (Tropic.Step.cmp_z q5 q24 q13 q9 q1 q23 :) :); have q27 := (fun (q12 : ¬Tropic.Cmp q5 q6 q13 q14) => have q17 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                         (Tropic.spot_intro q5 q16 2 q14 7 rfl rfl) q12 :); have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q17 (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 7 3))) q19 :); have q21 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q13 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) q14 _
                                         (@Tropic.spot_intro q5 _ 2 q14 7 rfl rfl) q13 _ (@Tropic.spot_intro q5 _ 1 q13 7 rfl rfl) (@Tropic.Op.subRow q5 q13 q14))) _ q20 :); (Tropic.Lin.finish q5 q16 true q13 true (Tropic.Pack.spot
                                         (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q13 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q21 0
                                         (@Tropic.checked q5 q16 _ 7 rfl rfl) q25 :) :); have q28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) (Tropic.Step.cmp_z q5 q24 q13 q9 q1) :);
                                         have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q14 7 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 q9 7 rfl rfl) t q28 (Tropic.Mag.rootMark q5 q24) :);
                                         have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q13 7 rfl rfl) _ _ (Tropic.spot_intro q5 q16 2 q14 7 rfl rfl) (Classical.byContradiction q27) (Tropic.Step.cmp_z q5 q24 q13 q9 q1)
                                         (Tropic.Mag.twoMark q5 q24) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q9 7 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q13 7 rfl rfl) q1 q11 _
                                         (Tropic.Mag.plus _ _ _ _ q29 _ q30) q31 :); (Tropic.Mag.finish _ _ q32 :)
                                       exact Classical.byContradiction q33)
  have inj := (z.ver_scalar_bijective hs c b0).1
  have carry : (z.ver s (z.scalar b)).image (m.reach U s.mu) = m.reach U s.mu := by
    apply Sub.eq_of_le_of_dim_ge (heard.ver h hs bb t)
    rw [inj.dim_image]
  rw [← Sub.leak_eq_zero,← inj.leak_image,carry,← Hom.image_comp,
    ← z.br_smul hs c cheap,Sub.leak_eq_zero]
  exact stable_ok r fit hs h heard preserve o (by (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 := z.toParams
                                                   let q3 := q2.toSettings
                                                   let q4 := Params.htB q2 (b • A)
                                                   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                   let q8 : (Hy ℝ) := hnatCast q3.T
                                                   let q9 := q8 ^ 4
                                                   let q10 := Scale.v q3.sharp
                                                   let q11 := Tropic.Step.one q7
                                                   have q12 := @Iff.mp _ (¬Tropic.Cmp q7 q10 q8 q11) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q3))
                                                   have q14 := fun (q5 : Tropic.Good q7 false false q9) => have q13 := (@Iff.mp (Tropic.Good q7 false false q9) (Tropic.Good q7 false false q8)
                                                     (Tropic.Step.pow_zero_link q7 q8 q9 3 rfl) q5 :); (Tropic.Step.cmp_z _ _ _ _ q12 q13 :)
                                                   let q15 : (Hy ℝ) := hnatCast q3.n
                                                   let q16 := Tropic.Op.inv q7 q15
                                                   let q17 := Params.priceB q2 A
                                                   let q18 := Tropic.Op.sub q7 q4 (q17 + 1 / q15)
                                                   let q19 : (Tropic.Basis q7) := { base := 27, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q15) (Tropic.fork q7 2 (fun h => q11) (Tropic.fork q7 3
                                                                                      (fun h => q4) fun h => q16))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q8) fun h => 1 / q15) (Tropic.fork q7 7 (fun h => q17) (Tropic.fork q7 8
                                                     (fun h => q17 + 1 / q15) fun h => q18))) }
                                                   have q20 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q19 2 q11 27 rfl rfl)
                                                   have q21 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q20) 5
                                                   let q22 := Tropic.Step.two q7
                                                   let q23 := Scale.v q3.G
                                                   have q24 := @Iff.mp _ (¬Tropic.Cmp q7 q22 q23 q11) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
                                                   have q25 := Tropic.Step.cmp_link q7 q10 q23 q11 (@And.right _ _ (@And.right _ _ (@Settings.on_G q3))) (Tropic.Step.cmp_z _ _ _ _ q24)
                                                   have q27 := @Iff.mp _ (¬Tropic.Cmp q7 q10 q15 q9) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                                   have q28 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q19 1 q15 27 rfl rfl) _ _ (Tropic.spot_intro q7 q19 4 q16 27 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q16)
                                                     (Tropic.Step.cmp_z _ _ _ _ q27)
                                                   have q29 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q28)
                                                   have q31 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q19 5 q8 27 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q9 27 rfl rfl) _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q9)
                                                     (Tropic.Step.cmp_z _ _ _ _ q12)
                                                   have q32 := Tropic.Mag.negUnit q7 q19 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) q31
                                                   have q34 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q7 q19 _ _ (@Tropic.spot_intro q7 q19 6 _ 27 rfl rfl) q16 _ (Tropic.spot_intro q7 q19 4 q16 27 rfl rfl) 1 1
                                                     (@Tropic.Op.scaleMul q7 q11 q16 _ 1 1 (@Tropic.Op.divRow q7 q11 q15) (@Tropic.Op.oneRow q7)))
                                                   have q35 := Tropic.Lin.rzPlus _ _ _ q34 _ (@Tropic.Lin.rzPlus q7 q19 _ (@Tropic.Lin.radd q7 q19 q17 _ (@Tropic.spot_intro q7 q19 7 q17 27 rfl rfl) _ _
                                                     (@Tropic.spot_intro q7 q19 6 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q19 8 _ 27 rfl rfl) rfl) _ (@Tropic.Lin.radd q7 q19 q18 _ (@Tropic.spot_intro q7 q19 9 q18 27 rfl rfl) _ _
                                                     (@Tropic.spot_intro q7 q19 8 _ 27 rfl rfl) q4 _ (Tropic.spot_intro q7 q19 3 q4 27 rfl rfl) (@Tropic.Op.subRow q7 q4 _)))
                                                   have q43 := @Iff.mp _ (Tropic.Good q7 true true q18) (@Tropic.Op.leSub q7 q4 _) p
                                                   have q44 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q7 q19 9 q18 27 rfl rfl) q43
                                                   have q54 := Tropic.Mag.ofUnit q7 q19 q10 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 4) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 27 0))))) q32
                                                   have q56 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 5) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.spot (Nat.pow 27 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 27 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 27 3)))))))) 27 rfl rfl
                                                   have q58 := fun (q1 : ¬Scale.Mod (Params.d q2) q4) => have q26 := (Tropic.Mag.strong _ _ q10 _ _ _ (Tropic.spot_intro q7 q19 2 q11 27 rfl rfl) _ _
                                                     (Tropic.spot_intro q7 q19 3 q4 27 rfl rfl) q1 q25 :); have q30 := (Tropic.Mag.plus _ _ _ _ q21 _ (Tropic.Mag.plus _ _ _ _ q26 _ q29) :); have q39 := (fun
                                                     (q36 : Tropic.Cmp q7 q22 q4 q17) => have q37 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q19 _ _ q17 _ (Tropic.spot_intro q7 q19 7 q17 27 rfl rfl) q11 _
                                                     (Tropic.spot_intro q7 q19 2 q11 27 rfl rfl) cheap (@Tropic.Step.cmp_link q7 q22 q4 q17 q36 (@Tropic.Step.cmp_z q7 _ q4 q11 q1)) (@Tropic.Mag.rootMark q7 _)) _
                                                     (@Tropic.Mag.weak q7 q19 _ q22 q4 _ (Tropic.spot_intro q7 q19 3 q4 27 rfl rfl) q17 _ (Tropic.spot_intro q7 q19 7 q17 27 rfl rfl) q36 (@Tropic.Step.cmp_z q7 _ q4 q11 q1)
                                                     (@Tropic.Mag.twoMark q7 _)) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 2 q11 27 rfl rfl) _ _ (Tropic.spot_intro q7 q19 3 q4 27 rfl rfl) q1 q25 _ q37
                                                     (@Tropic.checked q7 q19 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q38 :) :); have q40 := (Tropic.Lin.ofSmall q7 q19 true q4 true q17 (Tropic.Pack.spot (Nat.pow 27 7))
                                                     (Tropic.spot_intro q7 q19 7 q17 27 rfl rfl) q39 :); have q41 := (Tropic.Lin.plus q7 q19 true q4 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                     (Nat.pow 27 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 4)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7))
                                                     (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot
                                                     (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))))) (Tropic.Lin.ofZero _ _ true q4 _ q35) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q40 :);
                                                     have q49 := (fun (q46 : Tropic.Good q7 true true q4) => have q47 := (Tropic.Step.sign_zero q7 q4 (Params.htB_nonneg q2 (b • A)) q46 :); (Tropic.Step.cmp_z q7 (Scale.v
                                                     (Params.d q2)) q4 q11 q1 q47 :) :); have q51 := (fun (q33 : ¬Tropic.Cmp q7 q22 q4 q16) => have q42 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                     (Tropic.spot_intro q7 q19 4 q16 27 rfl rfl) q33 :); have q45 := (Tropic.Lin.plus q7 q19 true q4 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) q42 (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 27 9))) q44 :); (Tropic.Lin.finish q7 q19 true q4 true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q7 q19 3 q4 27 rfl rfl) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                     (Nat.pow 27 4)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 27 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))))
                                                     (Tropic.Lin.plus _ _ _ _ _ q41 _ q45) 0 (@Tropic.checked q7 q19 _ 27 rfl rfl) q49 :) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 3 q4 27 rfl rfl) _ _
                                                     (Tropic.spot_intro q7 q19 4 q16 27 rfl rfl) (Classical.byContradiction q51) (@Tropic.Step.cmp_z q7 _ q4 q11 q1) (Tropic.Mag.twoMark q7 q10) :); have q53 := (Tropic.Mag.plus _ _ _ _
                                                     (@Tropic.Mag.times q7 q19 q10 _ (@Tropic.Mag.strong q7 q19 q10 q10 q11 _ (Tropic.spot_intro q7 q19 2 q11 27 rfl rfl) q8 _ (Tropic.spot_intro q7 q19 5 q8 27 rfl rfl) q12 q25) 4) _ q52 :);
                                                     have q55 := (Tropic.Mag.plus _ _ _ _ q30 _ (Tropic.Mag.plus _ _ _ _ q54 _ q53) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q9 27 rfl rfl) _ _
                                                     (Tropic.spot_intro q7 q19 1 q15 27 rfl rfl) q27 q14 _ q55 q56 :); (Tropic.Mag.finish _ _ q57 :)
                                                   exact Classical.byContradiction q58))

end
end Marquee
end OAI.NumberTheory.RankCircuits.Square
