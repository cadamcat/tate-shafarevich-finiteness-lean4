-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Band

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj
namespace Menu
variable (d : Menu p)

namespace Band
variable {d} (b : d.Band)

/-- Throughput (unit for stratum normalization). -/
def step := d.left b.tilt p.base b.n.lo - d.left b.tilt p.base b.s.lo

theorem gain' :
    (b.n.mass - b.s.mass)/8 + p.V.dim/(40*tier z 6) ≤ b.step := b.gain

set_option maxHeartbeats 4000000 in
theorem safe_s_lo : p.base.Safe b.s.lo := by
  have k : payScale.Mod (min (d.pot b.tilt p.base b.s) 0).val := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := pot d b.tilt (base p) b.s
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Q 510000000
     let q7 := Ej 6
     let q8 := Scale.R.val (Scale.res z.G q7)
     let q9 := Tropic.Step.zero q5
     let q11 := q7 - q8
     have q12 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
     let q13 := Ej 0
     let q14 := Tropic.Step.one q5
     have q15 := @Iff.mp _ (¬Tropic.Cmp q5 q13 (Ej 5) q14) (@Iff.refl _) q12
     have q16 := Tropic.Step.cmp_link q5 (Scale.v compileScale) (Ej 5) q14 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q15)
     let q17 := Scale.R.val q2
     let q18 := @min (NSA.Obj.El (fixed ℝ)) _ q17 (@Scale.R.val z.G 0)
     let q19 := Tropic.Step.cost q5 q6
     let q20 := Tropic.Step.cost q5 (Scale.v compileScale)
     let q21 := Tropic.Op.inv q5 q8
     have q22 := Input.instLightGMarks z
     let q23 := Sector.mass b.n
     let q24 := Scale.R.val q23 - Scale.R.val (Sector.mass b.s)
     let q25 := Scale.R.val (q23 - Sector.mass b.s) / Scale.R.val (tier z 6)
     let q26 := Scale.R.val (dim p.V)
     let q27 := Scale.R.val (pot d b.tilt (base p) b.n)
     let q28 := q27 - q17
     let q29 := Scale.R.val (pot d b.tilt (base p) b.n - q2) - Scale.R.val ((q23 - Sector.mass b.s) / tier z 6)
     let q30 := max q29 0
     have q31 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q18) fun h => q11)) (Tropic.fork q5 3 (fun h => q19)
                                           (Tropic.fork q5 4 (fun h => q6) fun h => Ej 10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 10)) (Tropic.fork q5 7 (fun h => Ej 14) fun h => Tropic.Step.cost q5
                                           (Ej 14))) (Tropic.fork q5 9 (fun h => Ej 50) (Tropic.fork q5 10 (fun h => q7) fun h => Tropic.Step.cost q5 q7)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q20)
       (Tropic.fork q5 13 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 16 (fun h => q8) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q24)
       (Tropic.fork q5 19 (fun h => q25) fun h => q26)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q28) fun h => max (0 - q27) 0) (Tropic.fork q5 23 (fun h => q27) fun h => q30)))) }) 0 q14 21 rfl rfl
     have q32 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q18) fun h => q11)) (Tropic.fork q5 3 (fun h => q19)
                                           (Tropic.fork q5 4 (fun h => q6) fun h => Ej 10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 10)) (Tropic.fork q5 7 (fun h => Ej 14) fun h => Tropic.Step.cost q5
                                           (Ej 14))) (Tropic.fork q5 9 (fun h => Ej 50) (Tropic.fork q5 10 (fun h => q7) fun h => Tropic.Step.cost q5 q7)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q20)
       (Tropic.fork q5 13 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 16 (fun h => q8) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q24)
       (Tropic.fork q5 19 (fun h => q25) fun h => q26)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q28) fun h => max (0 - q27) 0) (Tropic.fork q5 23 (fun h => q27) fun h => q30)))) }) 1 q18 21 rfl rfl
     have q33 := Tropic.X.G.upper q5 (XRTrop.residue z.G) q18 (XRTrop.val z.G (min q2 0)) (@Eq.refl Bool true)
     have q35 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v payScale) (Scale.v z.G))
     have q37 := Tropic.checked q5 ({ base := 21, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q18) fun h => q11)) (Tropic.fork q5 3 (fun h => q19)
                                        (Tropic.fork q5 4 (fun h => q6) fun h => Ej 10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 10)) (Tropic.fork q5 7 (fun h => Ej 14) fun h => Tropic.Step.cost q5 (Ej 14)))
                                        (Tropic.fork q5 9 (fun h => Ej 50) (Tropic.fork q5 10 (fun h => q7) fun h => Tropic.Step.cost q5 q7)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q20) (Tropic.fork q5 13
       (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 16 (fun h => q8) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q24) (Tropic.fork q5 19
       (fun h => q25) fun h => q26)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q28) fun h => max (0 - q27) 0) (Tropic.fork q5 23 (fun h => q27) fun h => q30)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) 21 rfl rfl
     have q40 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v payScale) q7) (Ej 10)) (Ej 14)) (Scale.v z.G))
     have q43 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q18) fun h => q11)) (Tropic.fork q5 3 (fun h => q19)
                                           (Tropic.fork q5 4 (fun h => q6) fun h => Ej 10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 10)) (Tropic.fork q5 7 (fun h => Ej 14) fun h => Tropic.Step.cost q5
                                           (Ej 14))) (Tropic.fork q5 9 (fun h => Ej 50) (Tropic.fork q5 10 (fun h => q7) fun h => Tropic.Step.cost q5 q7)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q20)
       (Tropic.fork q5 13 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 16 (fun h => q8) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q24)
       (Tropic.fork q5 19 (fun h => q25) fun h => q26)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q28) fun h => max (0 - q27) 0) (Tropic.fork q5 23 (fun h => q27) fun h => q30)))) }) 6 (Tropic.Step.cost q5 (Ej 10)) 21 rfl rfl
     have q44 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 _ _ _ (@Tropic.Mag.leftMark q5 _ _ _ q40))
     have q45 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 10 rfl)
     have q46 := @Iff.mp _ (¬Tropic.Cmp q5 q7 (Ej 10) q14) (@Iff.refl _) q45
     let q47 := Tropic.Step.two q5
     have q48 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q18) fun h => q11)) (Tropic.fork q5 3 (fun h => q19)
                                           (Tropic.fork q5 4 (fun h => q6) fun h => Ej 10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 10)) (Tropic.fork q5 7 (fun h => Ej 14) fun h => Tropic.Step.cost q5
                                           (Ej 14))) (Tropic.fork q5 9 (fun h => Ej 50) (Tropic.fork q5 10 (fun h => q7) fun h => Tropic.Step.cost q5 q7)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q20)
       (Tropic.fork q5 13 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 16 (fun h => q8) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q24)
       (Tropic.fork q5 19 (fun h => q25) fun h => q26)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q28) fun h => max (0 - q27) 0) (Tropic.fork q5 23 (fun h => q27) fun h => q30)))) }) 5 (Ej 10) 21 rfl rfl
     have q49 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v payScale) q7) (Ej 10)) (Ej 14)) (Scale.v z.G))
     have q50 := Tropic.Mag.weak _ _ _ q47 _ _ q48 _ _ q43 (Tropic.Step.cost_lb q5 (Ej 10)) (Tropic.Step.cmp_z _ _ _ _ q46) q49
     have q51 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q43 q44) _ q50
     have q52 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q31)) _ q51
     have q53 := Tropic.checked q5 ({ base := 21, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q18) fun h => q11)) (Tropic.fork q5 3 (fun h => q19)
                                        (Tropic.fork q5 4 (fun h => q6) fun h => Ej 10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 10)) (Tropic.fork q5 7 (fun h => Ej 14) fun h => Tropic.Step.cost q5 (Ej 14)))
                                        (Tropic.fork q5 9 (fun h => Ej 50) (Tropic.fork q5 10 (fun h => q7) fun h => Tropic.Step.cost q5 q7)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q20) (Tropic.fork q5 13
       (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 16 (fun h => q8) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q24) (Tropic.fork q5 19
       (fun h => q25) fun h => q26)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q28) fun h => max (0 - q27) 0) (Tropic.fork q5 23 (fun h => q27) fun h => q30)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))))) 21 rfl rfl
     have q54 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q48 q46 q16 _ q52 q53
     have q55 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 10) 14 rfl)
     have q56 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 10) (Ej 14) q14) (@Iff.refl _) q55
     have q57 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q18) fun h => q11)) (Tropic.fork q5 3 (fun h => q19)
                                           (Tropic.fork q5 4 (fun h => q6) fun h => Ej 10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 10)) (Tropic.fork q5 7 (fun h => Ej 14) fun h => Tropic.Step.cost q5
                                           (Ej 14))) (Tropic.fork q5 9 (fun h => Ej 50) (Tropic.fork q5 10 (fun h => q7) fun h => Tropic.Step.cost q5 q7)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q20)
       (Tropic.fork q5 13 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 16 (fun h => q8) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q24)
       (Tropic.fork q5 19 (fun h => q25) fun h => q26)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q28) fun h => max (0 - q27) 0) (Tropic.fork q5 23 (fun h => q27) fun h => q30)))) }) 7 (Ej 14) 21 rfl rfl
     have q58 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q18) fun h => q11)) (Tropic.fork q5 3 (fun h => q19)
                                           (Tropic.fork q5 4 (fun h => q6) fun h => Ej 10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 10)) (Tropic.fork q5 7 (fun h => Ej 14) fun h => Tropic.Step.cost q5
                                           (Ej 14))) (Tropic.fork q5 9 (fun h => Ej 50) (Tropic.fork q5 10 (fun h => q7) fun h => Tropic.Step.cost q5 q7)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q20)
       (Tropic.fork q5 13 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 16 (fun h => q8) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q24)
       (Tropic.fork q5 19 (fun h => q25) fun h => q26)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q28) fun h => max (0 - q27) 0) (Tropic.fork q5 23 (fun h => q27) fun h => q30)))) }) 8 (Tropic.Step.cost q5 (Ej 14)) 21 rfl rfl
     have q59 := Tropic.Mag.weak _ _ _ q47 _ _ q57 _ _ q58 (Tropic.Step.cost_lb q5 (Ej 14)) (Tropic.Step.cmp_z _ _ _ _ q56) q49
     have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 8 _ 21 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (@Tropic.Mag.leftMark q5 _ _ _ q40))) _ q59
     have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q31)) _ q60
     have q62 := Tropic.checked q5 ({ base := 21, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q18) fun h => q11)) (Tropic.fork q5 3 (fun h => q19)
                                        (Tropic.fork q5 4 (fun h => q6) fun h => Ej 10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 10)) (Tropic.fork q5 7 (fun h => Ej 14) fun h => Tropic.Step.cost q5 (Ej 14)))
                                        (Tropic.fork q5 9 (fun h => Ej 50) (Tropic.fork q5 10 (fun h => q7) fun h => Tropic.Step.cost q5 q7)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q20) (Tropic.fork q5 13
       (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 16 (fun h => q8) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q24) (Tropic.fork q5 19
       (fun h => q25) fun h => q26)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q28) fun h => max (0 - q27) 0) (Tropic.fork q5 23 (fun h => q27) fun h => q30)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))))) 21 rfl rfl
     have q63 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q57 q56 q16 _ q61 q62
     have q65 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 50 rfl)
     have q66 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 14) (Ej 50) q14) (@Iff.refl _) q65
     have q67 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 9 _ 21 rfl rfl) _ _ q31 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q66) (Tropic.Mag.rightMark _ _ _ _ q40)
     have q68 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q18) fun h => q11)) (Tropic.fork q5 3 (fun h => q19)
                                           (Tropic.fork q5 4 (fun h => q6) fun h => Ej 10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 10)) (Tropic.fork q5 7 (fun h => Ej 14) fun h => Tropic.Step.cost q5
                                           (Ej 14))) (Tropic.fork q5 9 (fun h => Ej 50) (Tropic.fork q5 10 (fun h => q7) fun h => Tropic.Step.cost q5 q7)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q20)
       (Tropic.fork q5 13 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 16 (fun h => q8) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q24)
       (Tropic.fork q5 19 (fun h => q25) fun h => q26)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q28) fun h => max (0 - q27) 0) (Tropic.fork q5 23 (fun h => q27) fun h => q30)))) }) 9 (Ej 50) 21 rfl rfl
     have q69 := Tropic.checked q5 ({ base := 21, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q18) fun h => q11)) (Tropic.fork q5 3 (fun h => q19)
                                        (Tropic.fork q5 4 (fun h => q6) fun h => Ej 10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 10)) (Tropic.fork q5 7 (fun h => Ej 14) fun h => Tropic.Step.cost q5 (Ej 14)))
                                        (Tropic.fork q5 9 (fun h => Ej 50) (Tropic.fork q5 10 (fun h => q7) fun h => Tropic.Step.cost q5 q7)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q20) (Tropic.fork q5 13
       (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 16 (fun h => q8) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q24) (Tropic.fork q5 19
       (fun h => q25) fun h => q26)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q28) fun h => max (0 - q27) 0) (Tropic.fork q5 23 (fun h => q27) fun h => q30)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))) 21 rfl rfl
     have q70 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q68 q66 q16 _ q67 q69
     have q71 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 _ _ _ (@Tropic.Mag.leftMark q5 _ _ _ (@Tropic.Mag.leftMark q5 _ _ _ q40)))
     have q72 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q18) fun h => q11)) (Tropic.fork q5 3 (fun h => q19)
                                           (Tropic.fork q5 4 (fun h => q6) fun h => Ej 10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 10)) (Tropic.fork q5 7 (fun h => Ej 14) fun h => Tropic.Step.cost q5
                                           (Ej 14))) (Tropic.fork q5 9 (fun h => Ej 50) (Tropic.fork q5 10 (fun h => q7) fun h => Tropic.Step.cost q5 q7)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q20)
       (Tropic.fork q5 13 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 16 (fun h => q8) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q24)
       (Tropic.fork q5 19 (fun h => q25) fun h => q26)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q28) fun h => max (0 - q27) 0) (Tropic.fork q5 23 (fun h => q27) fun h => q30)))) }) 11 (Tropic.Step.cost q5 q7) 21 rfl rfl
     have q73 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 6 rfl)
     have q74 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 5) q7 q14) (@Iff.refl _) q73
     have q75 := Tropic.Mag.weak _ _ _ q47 _ _ (@Tropic.spot_intro q5 _ 10 q7 21 rfl rfl) _ _ q72 (Tropic.Step.cost_lb q5 q7) (Tropic.Step.cmp_z _ _ _ _ q74) q49
     have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q72 q71) _ q75
     have q77 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q31)) _ q76
     have q85 := fun (q83 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q9 q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q83)
     have q87 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v payScale) (Scale.v z.G)) _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q31))
     have q88 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q18) fun h => q11)) (Tropic.fork q5 3 (fun h => q19)
                                           (Tropic.fork q5 4 (fun h => q6) fun h => Ej 10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 10)) (Tropic.fork q5 7 (fun h => Ej 14) fun h => Tropic.Step.cost q5
                                           (Ej 14))) (Tropic.fork q5 9 (fun h => Ej 50) (Tropic.fork q5 10 (fun h => q7) fun h => Tropic.Step.cost q5 q7)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q20)
       (Tropic.fork q5 13 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 16 (fun h => q8) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q24)
       (Tropic.fork q5 19 (fun h => q25) fun h => q26)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q28) fun h => max (0 - q27) 0) (Tropic.fork q5 23 (fun h => q27) fun h => q30)))) }) 3 q19 21 rfl rfl
     have q89 := Tropic.Mag.scaleLB _ _ (Tropic.Mag.join q5 (Scale.v payScale) (Scale.v z.G)) _ _ q88
     have q93 := fun (q91 : Tropic.Good q5 false false q19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q91)
     have q99 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q18) fun h => q11)) (Tropic.fork q5 3 (fun h => q19)
                                           (Tropic.fork q5 4 (fun h => q6) fun h => Ej 10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 10)) (Tropic.fork q5 7 (fun h => Ej 14) fun h => Tropic.Step.cost q5
                                           (Ej 14))) (Tropic.fork q5 9 (fun h => Ej 50) (Tropic.fork q5 10 (fun h => q7) fun h => Tropic.Step.cost q5 q7)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q20)
       (Tropic.fork q5 13 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 16 (fun h => q8) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q24)
       (Tropic.fork q5 19 (fun h => q25) fun h => q26)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q28) fun h => max (0 - q27) 0) (Tropic.fork q5 23 (fun h => q27) fun h => q30)))) }) 4 q6 21 rfl rfl
     have q100 := @Iff.mp _ (¬Tropic.Cmp q5 q47 q6 q14) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q101 := Tropic.checked q5 ({ base := 21, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q18) fun h => q11)) (Tropic.fork q5 3 (fun h => q19)
                                         (Tropic.fork q5 4 (fun h => q6) fun h => Ej 10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 10)) (Tropic.fork q5 7 (fun h => Ej 14) fun h => Tropic.Step.cost q5 (Ej 14)))
                                         (Tropic.fork q5 9 (fun h => Ej 50) (Tropic.fork q5 10 (fun h => q7) fun h => Tropic.Step.cost q5 q7)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q20) (Tropic.fork q5 13
       (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 16 (fun h => q8) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q24) (Tropic.fork q5 19
       (fun h => q25) fun h => q26)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q28) fun h => max (0 - q27) 0) (Tropic.fork q5 23 (fun h => q27) fun h => q30)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))))) 21 rfl rfl
     have q103 := fun (q90 : Tropic.Cmp q5 q47 q19 q14) => have q94 := (Tropic.Mag.weak _ _ _ _ _ _ q88 _ _ q31 q90 q93 (Tropic.Mag.rootMark q5 q47) :); have q95 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q47 _
       (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q31))) _ q94 :); have q96 := (Tropic.Mag.forceMark _ _ _ _ _ q88 _ q95 (@Tropic.checked q5 _ _ 21 rfl (@Eq.refl Bool true)) :); have q97 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.marked _ _ _ _ _ q88 q96) _ (@Tropic.Mag.weak q5 _ q47 q47 q6 _ (@Tropic.spot_intro q5 _ 4 q6 21 rfl rfl) q19 _ q88 (@Tropic.Step.cost_lb q5 q6) q85 (Tropic.Mag.rootMark q5 q47)) :); have q98 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q5 _ q47 _ (@Tropic.Mag.ofOne q5 _ _ q31)) _ q97 :); have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q99 q100 q16 _ q98 q101 :); (Tropic.Mag.finish _ _ q102 :)
     have q104 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v payScale) (Scale.v z.G))
     have q105 := Tropic.Mag.weak _ _ _ q47 _ _ q88 _ _ q99 (Tropic.Step.cost_ub _ _ q103) q93 q104
     have q111 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q112 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q113 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q111 q112
     have q114 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q7 q8) (Tropic.X.NF.atom q5 q7) (Tropic.X.NF.atom q5 q8) q113
     have q116 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q117 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
     have q118 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q116 q111 q117
     have q120 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q121 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q122 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q111 q121
     have q124 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q13 q6)) (Tropic.Op.eqSub q5 q13 q6) (And.left (And.right (Ej_trigger 5)))
     have q125 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q126 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q127 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q125 q126
     have q128 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q13 q6) (Tropic.X.NF.atom q5 q13) (Tropic.X.NF.atom q5 q6) q127
     have q129 := Tropic.X.D.good _ _ q6 _ _ _ q128 (Tropic.Step.of_zero _ _ false q124)
     have q130 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q131 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q132 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q130 q131
     have q133 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q13 q7) (Tropic.X.NF.atom q5 q13) (Tropic.X.NF.atom q5 q7) q132
     have q134 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q13 q7)) (Tropic.Op.leSub q5 q13 q7) (@And.left _ _ (@Ej_trigger _))
     have q135 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q136 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q130 q135 q117
     have q137 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q133 q134) q136
     have q138 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q139 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q135 q138
     have q140 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q141 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q139 q140
     have q142 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q130 q138
     let q151 := Tropic.Op.sub q5 q9 q18
     have q152 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q153 := Tropic.X.NF.sub _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) _ _ (Tropic.Op.subRow q5 q9 q18) (@Eq.refl (Hy ℝ) q9) (Tropic.X.NF.atom q5 q18) q152
     have q162 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q163 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q152 q162
     have q164 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q17 q18) (Tropic.X.NF.atom q5 q17) (Tropic.X.NF.atom q5 q18) q163
     have q165 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q166 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q165 q152 q117
     let q169 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q13 (Ej 5)) q7) (Ej 10)) (Scale.v payScale)
     have q170 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q169)
     have q171 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q170)
     have q172 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q18) fun h => q11)) (Tropic.fork q5 3 (fun h => q19)
                                            (Tropic.fork q5 4 (fun h => q6) fun h => Ej 10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 10)) (Tropic.fork q5 7 (fun h => Ej 14) fun h => Tropic.Step.cost q5
                                            (Ej 14))) (Tropic.fork q5 9 (fun h => Ej 50) (Tropic.fork q5 10 (fun h => q7) fun h => Tropic.Step.cost q5 q7)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q20)
       (Tropic.fork q5 13 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 16 (fun h => q8) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q24)
       (Tropic.fork q5 19 (fun h => q25) fun h => q26)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q28) fun h => max (0 - q27) 0) (Tropic.fork q5 23 (fun h => q27) fun h => q30)))) }) 15 (Tropic.Step.cost q5 (Ej 5)) 21 rfl rfl
     have q173 := Tropic.Mag.marked _ _ _ _ _ q172 (Tropic.Mag.rightMark _ _ _ _ q171)
     have q174 := Tropic.Mag.plus _ _ _ _ q173 _ (@Tropic.Mag.weak q5 _ q169 q47 _ _ (@Tropic.spot_intro q5 _ 14 _ 21 rfl rfl) _ _ q172 (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q15) (@Tropic.Mag.twoMark q5 q169))
     have q175 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q31)) _ q174
     have q176 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ (@Tropic.spot_intro q5 _ 14 _ 21 rfl rfl) q15 q16 _ q175 (@Tropic.checked q5 _ _ 21 rfl (@Eq.refl Bool true))
     have q177 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q169 _ (@Tropic.Mag.ofOne q5 _ _ q31)) _ (@Tropic.Mag.plus q5 _ q169 _ (@Tropic.Mag.marked q5 _ q169 q7 _ q72 (@Tropic.Mag.rightMark q5 q169 _ q7
       (Tropic.Mag.leftMark _ _ _ _ q170))) _ (@Tropic.Mag.weak q5 _ q169 q47 q7 _ (@Tropic.spot_intro q5 _ 10 q7 21 rfl rfl) _ _ q72 (Tropic.Step.cost_lb q5 q7) (Tropic.Step.cmp_z _ _ _ _ q74) (@Tropic.Mag.twoMark q5 q169)))
     have q178 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ (@Tropic.spot_intro q5 _ 10 q7 21 rfl rfl) q74 q16 _ q177 (@Tropic.checked q5 _ _ 21 rfl (@Eq.refl Bool true))
     have q179 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q169 _ (@Tropic.Mag.ofOne q5 _ _ q31)) _ (@Tropic.Mag.plus q5 _ q169 _ (@Tropic.Mag.marked q5 _ q169 _ _ q43 (@Tropic.Mag.rightMark q5 q169 _ _ q170)) _
       (@Tropic.Mag.weak q5 _ q169 q47 _ _ q48 _ _ q43 (Tropic.Step.cost_lb q5 (Ej 10)) (Tropic.Step.cmp_z _ _ _ _ q46) (@Tropic.Mag.twoMark q5 q169)))
     have q180 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q48 q46 q16 _ q179 q53
     have q181 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q176 q178) q180
     have q182 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q57 q56 q16 _ (@Tropic.Mag.weak q5 _ q169 _ _ _ q57 q14 _ q31 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q56) (@Tropic.Mag.rightMark q5 q169 _ _
       (Tropic.Mag.rootMark q5 q169))) (@Tropic.checked q5 _ _ 21 rfl (@Eq.refl Bool true))
     let q184 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
     have q185 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q186 := Tropic.X.NF.sub q5 q9 q27 (0 - q27) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q184 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q27 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.Op.subRow q5 q9 q27) (@Eq.refl (Hy ℝ) q9) (Tropic.X.NF.atom q5 q27) q185
     have q187 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q188 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (max (0 - q27) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q5))))
     have q189 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q187 q188
     have q190 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (max (0 - q27) 0) (0 - q27)) (Tropic.X.NF.atom q5 (max (0 - q27) 0)) q186 q189
     have q191 := Tropic.X.D.good _ true q27 false _ _ q190 (Tropic.Op.maxX q5 (0 - q27) q9)
     have q193 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (max (0 - q27) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q194 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q184
     have q195 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (max (0 - q27) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q196 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q195 q194
     let q208 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
     let q209 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q208 q184
     have q210 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q211 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q210 q194
     have q212 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q27 q17) (Tropic.X.NF.atom q5 q27) (Tropic.X.NF.atom q5 q17) q211
     have q213 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q210 q187 q117
     have q215 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q187 q162
     have q216 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q217 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q210 q216
     have q221 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q225 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
     have q226 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q225
     have q227 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) (Scale.R.val (Sector.mass b.s)) _ _ _ 1 q226
     have q228 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q227 (@Eq.refl Bool true)
     have q229 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) (Scale.R.val q23) _ _ _ 1 q226
     have q230 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q229 rfl
     let q231 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (Sector.mass b.s)) (nat_lit 1) q225
     let q232 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val q23) (nat_lit 1) q225
     have q233 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q231) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q232)
     have q234 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q228 q230 q233
     have q235 := Tropic.Op.subRow q5 (Scale.R.val q23) (Scale.R.val (Sector.mass b.s))
     have q236 := Tropic.X.NF.atom q5 (Scale.R.val (Sector.mass b.s))
     have q237 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (Sector.mass b.s)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q238 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val q23) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q5))))
     have q239 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q237 q238
     have q240 := Tropic.X.NF.sub _ _ _ _ _ _ _ q235 (Tropic.X.NF.atom q5 (Scale.R.val q23)) q236 q239
     have q241 := Tropic.X.NF.mul _ q24 _ q25 _ _ _ (Tropic.Op.divRow q5 q24 q8) q240 (Tropic.X.NF.atom q5 q21) q234
     let q242 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q231) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q232)
     have q243 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q231 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q244 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q232 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q245 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q243 q244 q117
     have q256 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q257 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q208 q184
     have q258 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q231 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q259 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q208
     have q260 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q258 q259
     have q261 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q232 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q262 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q184
     have q263 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q261 q262
     have q264 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q260 q263 q257
     have q265 := Tropic.X.NF.sub q5 q28 q25 q29 q209 q242 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q231) q208)
       (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q184 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q232))) (Tropic.Op.subRow q5 q28 q25) q212 q241 q264
     have q266 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q243 q165 q117
     have q267 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q268 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q244 q267
     have q269 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q185 q268 q267
     have q270 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q266 q269 q267
     have q271 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q30 q29) (Tropic.X.NF.atom q5 q30) q265 q270
     have q272 := Tropic.X.D.good _ true q28 false _ _ q271 (Tropic.Op.maxX q5 q29 q9)
     have q273 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q274 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q232)
     have q275 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q273 q274
     have q276 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q232)
     have q277 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q275 q276
     have q278 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q231) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩)
       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩)
       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q232))
     have q279 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q277 q278
     have q281 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q282 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q258 q281
     have q283 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q284 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q261 q283
     have q285 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q286 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q282 q284 q285
     have q287 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q165 q185 q117
     have q298 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q18) fun h => q11)) (Tropic.fork q5 3 (fun h => q19)
                                            (Tropic.fork q5 4 (fun h => q6) fun h => Ej 10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 10)) (Tropic.fork q5 7 (fun h => Ej 14) fun h => Tropic.Step.cost q5
                                            (Ej 14))) (Tropic.fork q5 9 (fun h => Ej 50) (Tropic.fork q5 10 (fun h => q7) fun h => Tropic.Step.cost q5 q7)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q20)
       (Tropic.fork q5 13 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 16 (fun h => q8) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q24)
       (Tropic.fork q5 19 (fun h => q25) fun h => q26)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q28) fun h => max (0 - q27) 0) (Tropic.fork q5 23 (fun h => q27) fun h => q30)))) }) 16 q8 21 rfl rfl
     have q299 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q18) fun h => q11)) (Tropic.fork q5 3 (fun h => q19)
                                            (Tropic.fork q5 4 (fun h => q6) fun h => Ej 10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 10)) (Tropic.fork q5 7 (fun h => Ej 14) fun h => Tropic.Step.cost q5
                                            (Ej 14))) (Tropic.fork q5 9 (fun h => Ej 50) (Tropic.fork q5 10 (fun h => q7) fun h => Tropic.Step.cost q5 q7)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q20)
       (Tropic.fork q5 13 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 16 (fun h => q8) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q24)
       (Tropic.fork q5 19 (fun h => q25) fun h => q26)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q28) fun h => max (0 - q27) 0) (Tropic.fork q5 23 (fun h => q27) fun h => q30)))) }) 17 q21 21 rfl rfl
     have q305 := fun (q303 : Tropic.Good q5 false false q26) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q26) (¬Tropic.Good q5 true true q26) (Tropic.Op.ltNot q5 q9 q26) (@Iff.mp _ _ (@RTrop.lt _ _ _) (@And.left _ _
       (@tape_size z qi1 m p))) (Tropic.Step.of_zero q5 q26 true q303)
     have q309 := fun (q307 : Tropic.Good q5 false false q20) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q307)
     have q315 := fun (q306 : Tropic.Cmp q5 q47 q20 q14) => have q310 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 12 q20 21 rfl rfl) _ _ q31 q306 q309 (Tropic.Mag.twoMark q5 q13) :); have q311 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q5 _ q13 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q31))) _ q310 :); have q312 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 12 q20 21 rfl rfl) _ q311 (@Tropic.checked q5 _ _ 21 rfl
       (@Eq.refl Bool true)) :); have q313 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 14 _ 21 rfl rfl) _ _ q31 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q15) q312 :);
       have q314 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ (@Tropic.spot_intro q5 _ 14 _ 21 rfl rfl) q15 q16 _ q313 (@Tropic.checked q5 _ _ 21 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q314 :)
     have q316 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q18) fun h => q11)) (Tropic.fork q5 3 (fun h => q19)
                                            (Tropic.fork q5 4 (fun h => q6) fun h => Ej 10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 10)) (Tropic.fork q5 7 (fun h => Ej 14) fun h => Tropic.Step.cost q5
                                            (Ej 14))) (Tropic.fork q5 9 (fun h => Ej 50) (Tropic.fork q5 10 (fun h => q7) fun h => Tropic.Step.cost q5 q7)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q20)
       (Tropic.fork q5 13 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 16 (fun h => q8) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q24)
       (Tropic.fork q5 19 (fun h => q25) fun h => q26)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q28) fun h => max (0 - q27) 0) (Tropic.fork q5 23 (fun h => q27) fun h => q30)))) }) 12 q20 21 rfl rfl
     have q317 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q18) fun h => q11)) (Tropic.fork q5 3 (fun h => q19)
                                            (Tropic.fork q5 4 (fun h => q6) fun h => Ej 10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 10)) (Tropic.fork q5 7 (fun h => Ej 14) fun h => Tropic.Step.cost q5
                                            (Ej 14))) (Tropic.fork q5 9 (fun h => Ej 50) (Tropic.fork q5 10 (fun h => q7) fun h => Tropic.Step.cost q5 q7)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q20)
       (Tropic.fork q5 13 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 16 (fun h => q8) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q24)
       (Tropic.fork q5 19 (fun h => q25) fun h => q26)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q28) fun h => max (0 - q27) 0) (Tropic.fork q5 23 (fun h => q27) fun h => q30)))) }) 13 (Scale.v compileScale) 21 rfl rfl
     have q318 := Tropic.Mag.weak _ _ _ q47 _ _ q316 _ _ q317 (Tropic.Step.cost_ub _ _ q315) q309 (Tropic.Mag.twoMark q5 q169)
     have q319 := Tropic.Mag.plus _ _ _ _ q318 _ (@Tropic.Mag.weak q5 _ q169 _ _ _ q317 q14 _ q31 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q5 q47 q20 _ (Tropic.Step.cost_ub _ _ q315) q309) (Tropic.Mag.rightMark _ _ _ _ q171))
     have q320 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q169 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q31))) _ q319
     have q321 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 12 q20 21 rfl rfl) _ q320 (@Tropic.checked q5 _ _ 21 rfl (@Eq.refl Bool true))
     have q322 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 20 q26 21 rfl rfl) _ _ q31 (@And.left _ _ (@And.right _ _ (@tape_size z qi1 m p))) q305 q321
     have q323 := Tropic.Mag.plus _ _ _ _ q322 _ (@Tropic.Mag.scaleLB q5 _ q169 q6 _ q88)
     have q328 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q18) fun h => q11)) (Tropic.fork q5 3 (fun h => q19)
                                            (Tropic.fork q5 4 (fun h => q6) fun h => Ej 10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 10)) (Tropic.fork q5 7 (fun h => Ej 14) fun h => Tropic.Step.cost q5
                                            (Ej 14))) (Tropic.fork q5 9 (fun h => Ej 50) (Tropic.fork q5 10 (fun h => q7) fun h => Tropic.Step.cost q5 q7)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q20)
       (Tropic.fork q5 13 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 16 (fun h => q8) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q24)
       (Tropic.fork q5 19 (fun h => q25) fun h => q26)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q28) fun h => max (0 - q27) 0) (Tropic.fork q5 23 (fun h => q27) fun h => q30)))) }) 18 q24 21 rfl rfl
     have q329 := Tropic.spot_intro q5 ({ base := 21, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q18) fun h => q11)) (Tropic.fork q5 3 (fun h => q19)
                                            (Tropic.fork q5 4 (fun h => q6) fun h => Ej 10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 10)) (Tropic.fork q5 7 (fun h => Ej 14) fun h => Tropic.Step.cost q5
                                            (Ej 14))) (Tropic.fork q5 9 (fun h => Ej 50) (Tropic.fork q5 10 (fun h => q7) fun h => Tropic.Step.cost q5 q7)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q20)
       (Tropic.fork q5 13 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 16 (fun h => q8) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q24)
       (Tropic.fork q5 19 (fun h => q25) fun h => q26)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q28) fun h => max (0 - q27) 0) (Tropic.fork q5 23 (fun h => q27) fun h => q30)))) }) 20 q26 21 rfl rfl
     have q339 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
     have q340 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q339 (@Eq.refl Bool true)
     have q341 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q342 := Tropic.Op.subRow q5 (Scale.R.val q23) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) q26)
     have q343 := Tropic.Op.scaleMul q5 2 q26 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) q26) 1 2 rfl (Tropic.Op.castRow q5 2)
     have q344 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q339 rfl
     have q345 := Tropic.X.NF.scale q5 q26 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) q26) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
       (Tropic.X.NF.setup q5) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q26 (nat_lit 1) (@Cash.Proof.eps
       (Hy ℝ) (Tropic.X.NF.setup q5)))) 0 2 1 0 (@Eq.refl Bool true) q343 (Tropic.X.NF.atom q5 q26) q344
     have q346 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q347 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q346 q238
     have q348 := Tropic.X.NF.sub _ _ _ _ _ _ _ q342 (Tropic.X.NF.atom q5 (Scale.R.val q23)) q345 q347
     have q349 := @Iff.mp (Scale.R.val q23 ≤ Scale.R.val (2 * dim p.V)) (@Tropic.Good q5 true true (@Tropic.Op.sub q5 (Scale.R.val q23) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
       (@Scale.R.val z.G 2) q26))) (@Tropic.Op.leSub q5 _ _) (@Iff.mp _ _ (@RTrop.le _ q23 _) (@Sector.mass_le _ _ _ _ _))
     have q350 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val q23) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q351 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q346 q350 q117
     have q352 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q24 _ _ _ q348 q349) q351
     have q353 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val q23) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q5))))
     have q354 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q346 q353
     have q356 := Tropic.X.D.good q5 true q24 false (Scale.R.val (Sector.mass b.s)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (Sector.mass b.s)) (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) q236 (@Iff.mp _ _ (@RTrop.le _ _ _) (@Sector.mass_nonneg _ _ _ _ _))
     have q357 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (Sector.mass b.s)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val q23) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q358 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val (Sector.mass b.s)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q359 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Scale.R.val q23) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q360 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q358 q359 q117
     have q366 := fun (q1 : ¬Scale.Mod payScale (Scale.R.val (min q2 0))) => have q34 := (Tropic.Step.cmp_z q5 (Scale.v payScale) q18 q14 q1 :); have q36 := (Tropic.Mag.weak q5
       ({ base := 21, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q18) fun h => q11)) (Tropic.fork q5 3 (fun h => q19) (Tropic.fork q5 4 (fun h => q6) fun h =>
            Ej 10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 10)) (Tropic.fork q5 7 (fun h => Ej 14) fun h => Tropic.Step.cost q5 (Ej 14))) (Tropic.fork q5 9 (fun h => Ej 50) (Tropic.fork q5 10 (fun h => q7)
            fun h => Tropic.Step.cost q5 q7)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q20) (Tropic.fork q5 13 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5
       (Ej 5)) (Tropic.fork q5 16 (fun h => q8) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q24) (Tropic.fork q5 19 (fun h => q25) fun h => q26)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q28) fun h => max
       (0 - q27) 0) (Tropic.fork q5 23 (fun h => q27) fun h => q30)))) }) (Tropic.Mag.join q5 (Scale.v payScale) (Scale.v z.G)) (Scale.v z.G) q18 (Tropic.Pack.spot (Nat.pow 21 1)) q32 q14 (Tropic.Pack.spot (Nat.pow 21 0)) q31 q33 q34
       (Tropic.Mag.rightMark _ _ _ _ q35) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q32 q1 q16 _ q36 q37 :); have q41 := (Tropic.Mag.weak q5
       ({ base := 21, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q14) (Tropic.fork q5 1 (fun h => q18) fun h => q11)) (Tropic.fork q5 3 (fun h => q19) (Tropic.fork q5 4 (fun h => q6) fun h =>
            Ej 10))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Ej 10)) (Tropic.fork q5 7 (fun h => Ej 14) fun h => Tropic.Step.cost q5 (Ej 14))) (Tropic.fork q5 9 (fun h => Ej 50) (Tropic.fork q5 10 (fun h => q7)
            fun h => Tropic.Step.cost q5 q7)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q20) (Tropic.fork q5 13 (fun h => Scale.v compileScale) fun h => Ej 5)) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5
       (Ej 5)) (Tropic.fork q5 16 (fun h => q8) fun h => q21))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q24) (Tropic.fork q5 19 (fun h => q25) fun h => q26)) (Tropic.fork q5 22 (Tropic.fork q5 21 (fun h => q28) fun h => max
       (0 - q27) 0) (Tropic.fork q5 23 (fun h => q27) fun h => q30)))) }) (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v payScale) q7) (Ej 10)) (Ej 14)) (Scale.v z.G)) (Scale.v z.G) q18
       (Tropic.Pack.spot (Nat.pow 21 1)) q32 q14 (Tropic.Pack.spot (Nat.pow 21 0)) q31 q33 q34 (Tropic.Mag.rightMark _ _ _ _ q40) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q32 q1 q16 _ q41 q37 :);
       have q64 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q42 q54) q63 :); have q80 := (fun (q39 : ¬Tropic.Cmp q5 (Scale.v z.G) q7 q14) => have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _
       (@Tropic.spot_intro q5 _ 10 q7 21 rfl rfl) q39 q16 _ q77 (@Tropic.checked q5 _ _ 21 rfl (@Eq.refl Bool true)) :); have q79 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q64 q70) q78 :); (Tropic.Mag.finish _ _ q79 :) :);
       have q81 := (Tropic.Op.impApp _ _ (@Scale.res_approx z.G q7) (Classical.byContradiction q80) :); have q82 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.G) q14 q11) (@Iff.refl _) q81 :); have q110 := (fun
       (q10 : Tropic.Promo q5 true q6 q11) => have q86 := (Tropic.Step.cmp_link _ q47 _ _ (Tropic.Step.promo_cmp _ _ _ _ q10) q85 :); have q106 := (Tropic.Mag.plus _ _ _ _ q105 _ (@Tropic.Mag.weak q5 _ _ q47 q6 _ q99 q11 _
       (@Tropic.spot_intro q5 _ 2 q11 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q10) q85 q104) :); have q107 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q87 _ q89) _ q106 :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q5 _ 2 q11 21 rfl rfl) _ _ q31 q82 q86 _ q107 (@Tropic.checked q5 _ _ 21 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q38 q108) :) :);
       have q115 := (Tropic.X.D.lack q5 q6 true q11 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps
       (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) q114 q110 :);
       have q146 := (fun (q3 : ¬Tropic.Promo q5 true q6 q8) => have q119 := (Tropic.X.D.lack q5 q6 true q8 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q8 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q8) q3 :); have q123 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q119 q120) (Tropic.X.D.negate _ _ _ _ _ q115 q118) q122 :);
       have q143 := (Tropic.X.D.plus _ _ _ _ _ _ q123 (Tropic.X.D.plus _ _ _ _ _ _ q129 q137 q141) q142 :); have q144 := (Tropic.X.D.doneNeg _ _ _ _ _ q143 (Tropic.X.NF.atom q5 q6) q125 :); (@Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6)
       (Tropic.Op.ltNot q5 q9 q6) (@And.left _ _ (@Q_large _)) q144 :) :); have q157 := (fun (q150 : ¬Tropic.Cmp q5 q47 q18 q151) => have q154 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q153 q150) q152 :);
       have q155 := (Tropic.X.D.donePos _ _ _ _ q154 (Tropic.X.NF.atom q5 q18) :); (Tropic.Step.cmp_z q5 (Scale.v payScale) q18 q14 q1 q155 :) :); have q160 := (fun (q158 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q17 q18)) =>
       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q157) q34 (Tropic.Op.minComp q5 q17 q9 q158) :); have q161 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q160) :); have q167 := (Tropic.X.D.negate _ _ _ _ _
       (Tropic.X.D.good _ _ q18 _ _ _ q164 q161) q166 :); have q206 := (fun (q168 : Tropic.Promo q5 false q18 q27) => have q199 := (fun (q183 : ¬Tropic.Cmp q5 q47 q27 (max (0 - q27) 0)) => have q192 := (Tropic.X.D.small _ true _ true _ _
       (Tropic.X.NF.atom q5 (max (0 - q27) 0)) q183 :); have q197 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q192 q193) q191 q196 :); have q198 := (Tropic.X.D.donePos _ _ _ _ q197 (Tropic.X.NF.atom q5 q27) :);
       (Tropic.Step.promo_sign _ _ _ _ q168 q198 :) :); have q200 := (Tropic.Step.cmp_link _ q47 _ _ (Tropic.Step.promo_cmp _ _ _ _ q168) q34 :); have q201 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q199) q200 :);
       have q202 := (Tropic.Mag.strong _ _ q169 _ _ _ (@Tropic.spot_intro q5 _ 22 _ 21 rfl rfl) _ _ q31 (@Iff.mp _ _ (@Iff.refl _) (@Peak.nonneg z qi1 m p d _ _ _ (@peak z qi1 m p d b))) q201 :); have q203 := (Tropic.Mag.plus _ _ _ _ q202 _
       (@Tropic.Mag.plus q5 _ q169 _ (@Tropic.Mag.weak q5 _ q169 q47 q18 _ q32 q27 _ (@Tropic.spot_intro q5 _ 23 q27 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q168) q34 (@Tropic.Mag.twoMark q5 q169)) _ (@Tropic.Mag.weak q5 _ q169 q47 q27 _
       (@Tropic.spot_intro q5 _ 23 q27 21 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 22 _ 21 rfl rfl) (Classical.byContradiction q199) q200 (@Tropic.Mag.twoMark q5 q169))) :);
       have q204 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q32 q1 q16 _ q203 (@Tropic.checked q5 _ _ 21 rfl (@Eq.refl Bool true)) :); have q205 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q181 q182) q204 :);
       (Tropic.Mag.finish _ _ q205 :) :); have q207 := (Tropic.X.D.lack q5 q18 false q27 q184 (Tropic.X.NF.atom q5 q27) q206 :); have q224 := (fun (q149 : ¬Tropic.Promo q5 true q18 q28) => have q214 := (Tropic.X.D.negate _ _ _ _ _
       (Tropic.X.D.lack q5 q18 true q28 q209 q212 q149) q213 :); have q218 := (Tropic.X.D.plus _ _ _ _ _ _ q167 (Tropic.X.D.plus _ _ _ _ _ _ q207 q214 q215) q217 :); have q219 := (Tropic.X.D.donePos _ _ _ _ q218
       (Tropic.X.NF.atom q5 q18) :); have q220 := (Tropic.X.D.good _ _ q151 _ _ (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q18) q219 :); have q222 := (Tropic.Step.sign_zero _ q151 (Tropic.Op.minY q5 q17 q9) (Tropic.X.D.doneNeg _ _ _ _ _ q220 q153 q221) :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q157) q34 q222 :) :); have q248 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q224) :); have q254 := (fun (q247 : Tropic.Cmp q5 q47 q28 q30) => have q249 := (Tropic.Step.cmp_link _ _ _ _ q247
       (Tropic.Step.cmp_link _ q47 _ _ q248 q34) :); have q250 := (Tropic.Mag.strong _ _ q169 _ _ _ (@Tropic.spot_intro q5 _ 24 q30 21 rfl rfl) _ _ q31 (@Iff.mp _ _ (@Iff.refl _) (@floor z qi1 m p d b)) q249 :);
       have q251 := (Tropic.Mag.plus _ _ _ _ q250 _ (@Tropic.Mag.plus q5 _ q169 _ (@Tropic.Mag.weak q5 _ q169 q47 q18 _ q32 q28 _ (@Tropic.spot_intro q5 _ 21 q28 21 rfl rfl) q248 q34 (@Tropic.Mag.twoMark q5 q169)) _
       (@Tropic.Mag.weak q5 _ q169 q47 q28 _ (@Tropic.spot_intro q5 _ 21 q28 21 rfl rfl) q30 _ (@Tropic.spot_intro q5 _ 24 q30 21 rfl rfl) q247 (Tropic.Step.cmp_link _ q47 _ _ q248 q34) (@Tropic.Mag.twoMark q5 q169))) :);
       have q252 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q32 q1 q16 _ q251 (@Tropic.checked q5 _ _ 21 rfl (@Eq.refl Bool true)) :); have q253 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q181 q182) q252 :);
       (Tropic.Mag.finish _ _ q253 :) :); have q255 := (Tropic.X.D.small q5 true q28 true q30 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q30) q254 :); have q280 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q255 q256) q272 q279 :); have q290 := (fun (q148 : ¬Tropic.Promo q5 true q28 q25) =>
       have q246 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q5 q28 true q25 q242 q241 q148) q245 :); have q288 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q246 q280 q286) q212 q287 :); (Tropic.Step.promo_sign _ _ _ _
       (Classical.byContradiction q224) q288 :) :); have q293 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q290) :); have q297 := (fun (q292 : Tropic.Good q5 false false q8) => have q294 := (Iff.mpr
       (Tropic.Step.inv_good q5 q8 q21 rfl false false) q292 :); have q295 := (Tropic.Step.prod_right _ q24 _ q25 (Tropic.Op.divRow q5 q24 q8) q294 :); (Tropic.Step.cmp_link _ q47 _ _ q293
       (Tropic.Step.cmp_link _ q47 _ _ q248 q34) q295 :) :); have q300 := (Tropic.Mag.ofInv _ _ _ _ q298 _ _ q299 (@Eq.refl (Hy ℝ) q21) q297 :); have q301 := (Tropic.Mag.ofUnit _ _ q169 _ (Tropic.Mag.negUnit _ _ _ q300) :);
       have q302 := (Tropic.Mag.plus _ _ _ _ q301 _ (@Tropic.Mag.ofUnit q5 _ q169 _ (@Tropic.Mag.ofMul q5 _ q24 _ (@Tropic.spot_intro q5 _ 18 q24 21 rfl rfl) q21 _ q299 q25 _ (@Tropic.spot_intro q5 _ 19 q25 21 rfl rfl)
       (Tropic.Op.divRow q5 q24 q8) (@Tropic.Step.cmp_link q5 q47 q28 q25 q293 (Tropic.Step.cmp_link _ q47 _ _ q248 q34)))) :); have q327 := (fun (q324 : Tropic.Good q5 false false q24) => have q325 := (Tropic.Step.prod_left q5 q24 q21 q25
       (Tropic.Op.divRow q5 q24 q8) q324 :); (Tropic.Step.cmp_link _ q47 _ _ q293 (Tropic.Step.cmp_link _ q47 _ _ q248 q34) q325 :) :); have q337 := (fun (q291 : Tropic.Cmp q5 q47 q24 q26) =>
       have q330 := (Tropic.Mag.weak _ _ _ _ _ _ q328 _ _ q329 q291 q327 (Tropic.Mag.twoMark q5 q169) :); have q331 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q169 q47 q28 _ (@Tropic.spot_intro q5 _ 21 q28 21 rfl rfl) q25 _
       (@Tropic.spot_intro q5 _ 19 q25 21 rfl rfl) q293 (Tropic.Step.cmp_link _ q47 _ _ q248 q34) (Tropic.Mag.twoMark q5 q169)) _ q330 :); have q332 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q169 q47 q6 _ q99 q8 _ q298
       (@Tropic.Step.promo_cmp q5 q6 q8 _ (Classical.byContradiction q146)) q85 (Tropic.Mag.twoMark q5 q169)) _ q331 :); have q333 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 _ q169 _ (@Tropic.Mag.weak q5 _ q169 q47 q19 _ q88 q6 _ q99
       (Tropic.Step.cost_ub _ _ q103) q93 (Tropic.Mag.twoMark q5 q169)) _ (@Tropic.Mag.weak q5 _ q169 q47 q18 _ q32 q28 _ (@Tropic.spot_intro q5 _ 21 q28 21 rfl rfl) q248 q34 (Tropic.Mag.twoMark q5 q169))) _ q332 :);
       have q334 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q302 _ q323) _ q333 :); have q335 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q32 q1 q16 _ q334 (@Tropic.checked q5 _ _ 21 rfl (@Eq.refl Bool true)) :);
       have q336 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q181 q182) q335 :); (Tropic.Mag.finish _ _ q336 :) :); have q338 := (Tropic.X.D.small q5 true q24 true q26 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
       (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q26) q337 :); have q355 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.scale _ _ _ _ _ _ _ _ q338 q340) q352 q354 :); have q361 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q356 q355 q357) q240 q360 :); have q364 := (fun (q147 : Tropic.Good q5 true false q8) =>
       have q362 := (Tropic.Step.prod_sign q5 q24 q21 q25 (Tropic.Op.divRow q5 q24 q8) true false q361 (@Iff.mpr _ _ (@Tropic.Step.inv_good q5 q8 q21 (@Eq.refl (Hy ℝ) q21) _ _) q147) :); (Tropic.Step.promo_sign _ _ _ _
       (Classical.byContradiction q290) q362 :) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q146) (Tropic.Step.sign_cover _ _ q364) :)
     exact Classical.byContradiction q366)
  exact (d.safe_of_pot (a := p.base) (x := b.s) p.base_rated b.tint.1 k).1

set_option maxHeartbeats 4000000 in
theorem step_size :
    0 < b.step ∧ payScale.Mod b.step.val ∧ ¬ (EjS 6).Tiny b.step.val := by
  have lb : p.V.dim/(40*tier z 6) ≤ b.step := by
    linarith only [b.gain',Sector.mass_mono b.le]
  have pos : 0 < b.step := by (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1
                               have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                               let q5 := Tropic.Step.one q4
                               have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 5) q5) (@Iff.refl _) q2
                               have q7 := Tropic.Step.cmp_link q4 (Scale.v compileScale) (Ej 5) q5 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                               let q8 := Ej 6
                               have q9 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) (Ej 5)) q8) (Scale.v z.G))
                               have q10 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9)
                               let q11 := Scale.R.val (Scale.res z.G q8)
                               let q12 := q8 - q11
                               let q13 := Q 510000000
                               let q14 := Tropic.Step.cost q4 q13
                               have q15 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Ej 5) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Ej 5)) fun h => q8))
                                                                     (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q8) fun h => Ej 50) (Tropic.fork q4 6 (fun h => q12) (Tropic.fork q4 7 (fun h => q14) fun h =>
                                 q13))) }) 2 (Tropic.Step.cost q4 (Ej 5)) 9 rfl rfl
                               have q16 := Tropic.Mag.marked _ _ _ _ _ q15 (Tropic.Mag.rightMark _ _ _ _ q10)
                               have q17 := Tropic.Mag.plus _ _ _ _ q16 _ (@Tropic.Mag.weak q4 _ _ _ _ _ (@Tropic.spot_intro q4 _ 1 _ 9 rfl rfl) _ _ q15 (@Tropic.Step.cost_lb q4 _) (Tropic.Step.cmp_z _ _ _ _ q6) (@Tropic.Mag.twoMark q4 _))
                               have q18 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q5 9 rfl rfl))) _ q17
                               have q19 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Ej 5) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Ej 5)) fun h => q8))
                                                                     (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q8) fun h => Ej 50) (Tropic.fork q4 6 (fun h => q12) (Tropic.fork q4 7 (fun h => q14) fun h =>
                                 q13))) }) 0 q5 9 rfl rfl
                               have q20 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Ej 5) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Ej 5)) fun h => q8))
                                                                     (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q8) fun h => Ej 50) (Tropic.fork q4 6 (fun h => q12) (Tropic.fork q4 7 (fun h => q14) fun h =>
                                 q13))) }) 1 (Ej 5) 9 rfl rfl
                               have q21 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Ej 5) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Ej 5)) fun h => q8))
                                                                  (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q8) fun h => Ej 50) (Tropic.fork q4 6 (fun h => q12) (Tropic.fork q4 7 (fun h => q14) fun h => q13))) })
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                               have q22 := Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q20 q6 q7 _ q18 q21
                               have q23 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 6 rfl)
                               have q24 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 5) q8 q5) (@Iff.refl _) q23
                               let q25 := Tropic.Step.two q4
                               have q26 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Ej 5) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Ej 5)) fun h => q8))
                                                                     (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q8) fun h => Ej 50) (Tropic.fork q4 6 (fun h => q12) (Tropic.fork q4 7 (fun h => q14) fun h =>
                                 q13))) }) 3 q8 9 rfl rfl
                               have q27 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Ej 5) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Ej 5)) fun h => q8))
                                                                     (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q8) fun h => Ej 50) (Tropic.fork q4 6 (fun h => q12) (Tropic.fork q4 7 (fun h => q14) fun h =>
                                 q13))) }) 4 (Tropic.Step.cost q4 q8) 9 rfl rfl
                               have q28 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) (Ej 5)) q8) (Scale.v z.G))
                               have q29 := Tropic.Mag.weak _ _ _ q25 _ _ q26 _ _ q27 (Tropic.Step.cost_lb q4 q8) (Tropic.Step.cmp_z _ _ _ _ q24) q28
                               have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ q8 _ (@Tropic.spot_intro q4 _ 4 _ 9 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ q8 (Tropic.Mag.leftMark _ _ _ _ q9))) _ q29
                               have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q19)) _ q30
                               have q32 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Ej 5) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Ej 5)) fun h => q8))
                                                                  (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q8) fun h => Ej 50) (Tropic.fork q4 6 (fun h => q12) (Tropic.fork q4 7 (fun h => q14) fun h => q13))) })
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))))) 9 rfl rfl
                               have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q26 q24 q7 _ q31 q32
                               have q34 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 50 rfl)
                               have q35 := @Iff.mp _ (¬Tropic.Cmp q4 q8 (Ej 50) q5) (@Iff.refl _) q34
                               have q36 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 9 rfl rfl) _ _ q19 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q35) (@Tropic.Mag.rightMark q4 _ _ _ q9)
                               have q37 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Ej 5) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Ej 5)) fun h => q8))
                                                                     (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q8) fun h => Ej 50) (Tropic.fork q4 6 (fun h => q12) (Tropic.fork q4 7 (fun h => q14) fun h =>
                                 q13))) }) 5 (Ej 50) 9 rfl rfl
                               have q38 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Ej 5) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Ej 5)) fun h => q8))
                                                                  (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q8) fun h => Ej 50) (Tropic.fork q4 6 (fun h => q12) (Tropic.fork q4 7 (fun h => q14) fun h => q13))) })
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 9 5))))) 9 rfl rfl
                               have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q37 q35 q7 _ q36 q38
                               have q40 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q22 q33) q39
                               have q43 := fun (q41 : ¬Tropic.Cmp q4 (Scale.v z.G) q8 q5) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q4 _ _ _ q40 (@Tropic.Mag.forceOut q4 _ _ _ q5 _ q19 q8 _ q26 q41 q7 _ q31 q32))
                               have q44 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q8) (Classical.byContradiction q43)
                               have q45 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.G) q5 q12) (@Iff.refl _) q44
                               let q47 := Tropic.Step.zero q4
                               have q50 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 38)
                               let q51 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 40) (Scale.R.val (tier z 6))
                               have q52 := Input.instLightGMarks z
                               let q53 := Scale.R.val (dim p.V)
                               have q56 := fun (q54 : Tropic.Good q4 false false q53) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q53) (¬Tropic.Good q4 true true q53) (Tropic.Op.ltNot q4 q47 q53) (@Iff.mp _ _
                                 (@RTrop.lt _ _ _) (@And.left _ _ (@tape_size z qi1 m p))) (Tropic.Step.of_zero q4 q53 true q54)
                               let q58 := Tropic.Op.inv q4 q51
                               have q62 := fun (q60 : Tropic.Good q4 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q47 q13) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q13 true q60)
                               let q63 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                               let q64 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨40, 0, 0⟩) q63
                               have q65 := Tropic.Op.scaleMul q4 40 q11 q51 1 40 rfl (Tropic.Op.castRow q4 40)
                               have q66 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q63
                               have q67 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) q66 rfl
                               have q68 := Tropic.X.NF.scale q4 q11 q51 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q63) q64 0 40 39 0 rfl q65 (Tropic.X.NF.atom q4 q11) q67
                               have q70 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 39⟩) (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
                               have q79 := fun (q77 : ¬Tropic.Good q4 true false q53) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q53) (¬Tropic.Good q4 true true q53) (Tropic.Op.ltNot q4 q47 q53) (@Iff.mp _ _
                                 (@RTrop.lt _ _ _) (@And.left _ _ (@tape_size z qi1 m p))) (Tropic.Step.sign_cover _ _ q77)
                               let q80 := q53 / Scale.R.val (40 * tier z 6)
                               have q87 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val (step b)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩)
                                 (⟨0, 1, 0⟩) rfl
                               have q88 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q58 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                               have q89 := @Cash.Proof.preL _ (Tropic.X.NF.setup q4) q53 _ _ _ 1 q88
                               have q90 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q89 (@Eq.refl Bool true)
                               have q91 := Tropic.X.NF.mul _ q53 _ q80 _ _ _ (Tropic.Op.divRow q4 q53 q51) (Tropic.X.NF.atom q4 q53) (Tropic.X.NF.atom q4 q58) q90
                               have q92 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val (step b)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩)
                                 (⟨1, 0, 0⟩) rfl
                               have q93 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q53 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
                                 (Tropic.X.NF.setup q4) q58 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))))
                               have q94 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q92 q93
                               have q95 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q80 (Scale.R.val (step b))) q91 (Tropic.X.NF.atom q4 (Scale.R.val (step b))) q94
                               have q96 := Tropic.Op.leSub q4 q80 (Scale.R.val (step b))
                               have q97 := Iff.mp (@RTrop.le _ _ _) lb
                               have q98 := (Iff.mp q96 (by exact_mod_cast q97) : (Tropic.Good q4 true true (Tropic.Op.sub q4 q80 (Scale.R.val (step b)))))
                               have q99 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                               have q100 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q53 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q58 (nat_lit 1) (@Cash.Proof.eps
                                 (Hy ℝ) (Tropic.X.NF.setup q4)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q101 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q92 q100 q99
                               have q102 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q80 _ _ _ q95 q98) q101
                               have q103 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q53 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
                                 (Tropic.X.NF.setup q4) q58 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))))
                               have q104 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q92 q103
                               have q106 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q53 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q58 (nat_lit 1) (@Cash.Proof.eps
                                 (Hy ℝ) (Tropic.X.NF.setup q4)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q112 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨0, 1, 39⟩) (⟨40, 0, 0⟩) (⟨0, 1, 0⟩) q66 rfl
                               have q113 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q117 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q118 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                 (Tropic.X.NF.setup q4))))
                               have q119 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q113 q118
                               have q120 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q8 q11) (Tropic.X.NF.atom q4 q8) (Tropic.X.NF.atom q4 q11) q119
                               have q122 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q123 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q122 q113 q99
                               have q124 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                 (Tropic.X.NF.setup q4))))
                               have q125 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q113 q124
                               have q127 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q13)) (Tropic.Op.eqSub q4 (Ej 0) q13) (And.left (And.right (Ej_trigger 5)))
                               have q128 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q129 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                 (Tropic.X.NF.setup q4))))
                               have q130 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q128 q129
                               have q131 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) q13) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 q13) q130
                               have q132 := Tropic.X.D.good _ _ q13 _ _ _ q131 (Tropic.Step.of_zero _ _ false q127)
                               have q133 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q134 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q133 q129
                               have q135 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) q8) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 q8) q134
                               have q136 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) q8)) (Tropic.Op.leSub q4 (Ej 0) q8) (@And.left _ _ (@Ej_trigger _))
                               have q137 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q138 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q133 q137 q99
                               have q139 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q13 _ _ _ q135 q136) q138
                               have q140 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                 (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                               have q141 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                 (Tropic.X.NF.setup q4) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q13
                                 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))))
                               have q142 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q140 q137 q141
                               have q143 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                 (Tropic.X.NF.setup q4))))
                               have q144 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q133 q143
                               have q150 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) (Ej 5)) q8) (Scale.v z.G)) _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q19))
                               have q151 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Ej 5) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Ej 5)) fun h => q8))
                                                                      (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q8) fun h => Ej 50) (Tropic.fork q4 6 (fun h => q12) (Tropic.fork q4 7 (fun h => q14) fun h =>
                                 q13))) }) 7 q14 9 rfl rfl
                               have q152 := Tropic.Mag.scaleLB _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) (Ej 5)) q8) (Scale.v z.G)) _ _ q151
                               have q156 := fun (q154 : Tropic.Good q4 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q154)
                               have q162 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Ej 5) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Ej 5)) fun h => q8))
                                                                      (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q8) fun h => Ej 50) (Tropic.fork q4 6 (fun h => q12) (Tropic.fork q4 7 (fun h => q14) fun h =>
                                 q13))) }) 8 q13 9 rfl rfl
                               have q163 := @Iff.mp _ (¬Tropic.Cmp q4 q25 q13 q5) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                               have q164 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Ej 5) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Ej 5)) fun h => q8))
                                                                   (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q8) fun h => Ej 50) (Tropic.fork q4 6 (fun h => q12) (Tropic.fork q4 7 (fun h => q14) fun h => q13))) })
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))))))) 9 rfl rfl
                               have q166 := fun (q153 : Tropic.Cmp q4 q25 q14 q5) => have q157 := (Tropic.Mag.weak _ _ _ _ _ _ q151 _ _ q19 q153 q156 (Tropic.Mag.rootMark q4 q25) :); have q158 := (Tropic.Mag.plus _ _ _ _
                                 (@Tropic.Mag.ofUnit q4 _ q25 _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q19))) _ q157 :); have q159 := (Tropic.Mag.forceMark _ _ _ _ _ q151 _ q158 (@Tropic.checked q4 _ _ 9 rfl
                                 (@Eq.refl Bool true)) :); have q160 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q151 q159) _ (@Tropic.Mag.weak q4 _ q25 q25 q13 _ (@Tropic.spot_intro q4 _ 8 q13 9 rfl rfl) q14 _ q151
                                 (@Tropic.Step.cost_lb q4 q13) q62 (Tropic.Mag.rootMark q4 q25)) :); have q161 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q25 _ (@Tropic.Mag.ofOne q4 _ _ q19)) _ q160 :);
                                 have q165 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q162 q163 q7 _ q161 q164 :); (Tropic.Mag.finish _ _ q165 :)
                               have q167 := Tropic.Mag.weak _ _ _ q25 _ _ q151 _ _ (@Tropic.spot_intro q4 _ 8 q13 9 rfl rfl) (Tropic.Step.cost_ub _ _ q166) q156 q28
                               have q172 := fun (q1 : ¬0 < step b) => have q85 := (fun (q83 : ¬Tropic.Good q4 true true (Scale.R.val (step b))) => have q84 := (Iff.mpr (@RTrop.lt z.G 0 (step b)) (@Iff.mpr _ _
                                 (@Tropic.Op.ltNot q4 q47 _) q83) :); (q1 q84 :) :); have q86 := (Tropic.X.D.good q4 true q80 true (Scale.R.val (step b)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                 (Tropic.X.NF.setup q4) (Scale.R.val (step b)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (Tropic.X.NF.atom q4 (Scale.R.val (step b))) (Classical.byContradiction q85) :);
                                 have q105 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q86 q87) q102 q104 :); have q107 := (fun (q82 : ¬Tropic.Good q4 true true q80) => q82 (Tropic.X.D.doneNeg _ _ _ _ _ q105 q91 q106) :);
                                 have q115 := (fun (q48 : Tropic.Promo q4 true q13 q11) => have q73 := (fun (q59 : ¬Tropic.Cmp q4 q25 q11 q51) => have q69 := (Tropic.X.D.small q4 false q11 false q51 q64 q68 q59 :);
                                 have q71 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q69 q70) (Tropic.X.NF.atom q4 q11) :); (Tropic.Step.cmp_link _ q25 _ _ (Tropic.Step.promo_cmp _ _ _ _ q48) q62 q71 :) :);
                                 have q74 := (Tropic.Step.cmp_link _ q25 _ _ (Tropic.Step.promo_cmp _ _ _ _ q48) q62 :); have q76 := (fun (q57 : Tropic.Good q4 false false q58) => Tropic.Step.cmp_link _ _ _ _
                                 (Classical.byContradiction q73) q74 (@Iff.mp _ _ (@Tropic.Step.inv_good q4 q51 q58 rfl _ _) q57) :); have q110 := (fun (q49 : Tropic.Good q4 true false q51) =>
                                 have q81 := (Tropic.Step.prod_sign q4 q53 q58 q80 (Tropic.Op.divRow q4 q53 q51) false false (Classical.byContradiction q79) (@Iff.mpr _ _ (@Tropic.Step.inv_good q4 q51 q58 rfl _ _) q49) :);
                                 have q108 := (Tropic.Step.sign_zero _ _ q81 (Classical.byContradiction q107) :); (Tropic.Step.prod_nz q4 q53 q58 q80 (Tropic.Op.divRow q4 q53 q51) q56 q76 q108 :) :);
                                 have q111 := (Tropic.X.D.good q4 true q11 true q51 q64 q68 (Tropic.Step.sign_cover _ _ q110) :); have q114 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q111 q112)
                                 (Tropic.X.NF.atom q4 q11) q113 :); (Tropic.Step.promo_sign _ _ _ _ q48 q114 :) :); have q116 := (Tropic.X.D.lack q4 q13 true q11 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q63)
                                 (Tropic.X.NF.atom q4 q11) q115 :); have q148 := (fun (q46 : ¬Tropic.Promo q4 true q13 q12) => have q121 := (Tropic.X.D.lack q4 q13 true q12 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf
                                 (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4)
                                 (⟨0, 1, 0⟩) q63)) q120 q46 :); have q126 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q116 q117) (Tropic.X.D.negate _ _ _ _ _ q121 q123) q125 :);
                                 have q145 := (Tropic.X.D.plus _ _ _ _ _ _ q126 (Tropic.X.D.plus _ _ _ _ _ _ q132 q139 q142) q144 :); have q146 := (Tropic.X.D.doneNeg _ _ _ _ _ q145 (Tropic.X.NF.atom q4 q13) q128 :); (@Iff.mp (0 < q13)
                                 (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q47 q13) (@And.left _ _ (@Q_large _)) q146 :) :); have q149 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q148) :);
                                 have q168 := (Tropic.Mag.plus _ _ _ _ q167 _ (@Tropic.Mag.weak q4 _ _ q25 q13 _ q162 q12 _ (@Tropic.spot_intro q4 _ 6 q12 9 rfl rfl) q149 q62 q28) :); have q169 := (Tropic.Mag.plus _ _ _ _
                                 (Tropic.Mag.plus _ _ _ _ q150 _ q152) _ q168 :); have q170 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 6 q12 9 rfl rfl) _ _ q19 q45 (Tropic.Step.cmp_link _ q25 _ _ q149 q62) _ q169
                                 (@Tropic.checked q4 _ _ 9 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q40 q170) :)
                               exact Classical.byContradiction q172)
  refine ⟨pos,?_,by (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     let q2 := Scale.R.val (step b)
                     have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                     let q6 := Ej 0
                     let q7 := Tropic.Step.one q5
                     have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Ej 5) q7) (@Iff.refl _) q3
                     have q9 := Tropic.Step.cmp_link q5 (Scale.v compileScale) (Ej 5) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                     let q10 := Tropic.Mag.join q5 q6 (Ej 5)
                     let q11 := Ej 6
                     let q12 := Tropic.Mag.join q5 (Tropic.Mag.join q5 q10 q11) (Scale.v z.G)
                     have q13 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q12)
                     have q14 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
                     let q15 := Scale.R.val (Scale.res z.G q11)
                     let q16 := q11 - q15
                     let q17 := Q 510000000
                     let q18 := Tropic.Step.cost q5 q17
                     let q19 := Tropic.Op.mul q5 q2 q16
                     let q20 := Tropic.Op.mul q5 q2 q17
                     let q21 := Tropic.Op.mul q5 q2 q15
                     let q22 := Tropic.Step.cost q5 (Scale.v compileScale)
                     have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 38)
                     let q24 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 40) (Scale.R.val (tier z 6))
                     let q25 := Tropic.Op.inv q5 q24
                     have q26 := Input.instLightGMarks z
                     let q27 := Scale.R.val (dim p.V)
                     let q28 := q27 / Scale.R.val (40 * tier z 6)
                     let q29 := Tropic.Op.mul q5 q2 q11
                     let q30 := Tropic.Op.mul q5 q2 q6
                     have q31 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => Ej 5) fun h => Tropic.Step.cost q5 (Ej 5)))
                                                           (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q11) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q16) (Tropic.fork q5 7
                                                           (fun h => q18) fun h => q17)) (Tropic.fork q5 9 (fun h => q2) (Tropic.fork q5 10 (fun h => q19) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h =>
                       q15) (Tropic.fork q5 13 (fun h => q21) fun h => q22)) (Tropic.fork q5 15 (fun h => Scale.v compileScale) (Tropic.fork q5 16 (fun h => q24) fun h => q25))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q27)
                       (Tropic.fork q5 19 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 22 (fun h => q6) fun h => q30)))) }) 2 (Tropic.Step.cost q5 (Ej 5)) 25 rfl rfl
                     have q32 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q31 q14) _ (@Tropic.Mag.weak q5 _ q12 _ _ _ (@Tropic.spot_intro q5 _ 1 _ 25 rfl rfl) _ _ q31 (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q8)
                       (@Tropic.Mag.twoMark q5 q12))
                     have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q7 25 rfl rfl))) _ q32
                     have q34 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => Ej 5) fun h => Tropic.Step.cost q5 (Ej 5)))
                                                           (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q11) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q16) (Tropic.fork q5 7
                                                           (fun h => q18) fun h => q17)) (Tropic.fork q5 9 (fun h => q2) (Tropic.fork q5 10 (fun h => q19) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h =>
                       q15) (Tropic.fork q5 13 (fun h => q21) fun h => q22)) (Tropic.fork q5 15 (fun h => Scale.v compileScale) (Tropic.fork q5 16 (fun h => q24) fun h => q25))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q27)
                       (Tropic.fork q5 19 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 22 (fun h => q6) fun h => q30)))) }) 0 q7 25 rfl rfl
                     have q35 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => Ej 5) fun h => Tropic.Step.cost q5 (Ej 5)))
                                                           (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q11) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q16) (Tropic.fork q5 7
                                                           (fun h => q18) fun h => q17)) (Tropic.fork q5 9 (fun h => q2) (Tropic.fork q5 10 (fun h => q19) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h =>
                       q15) (Tropic.fork q5 13 (fun h => q21) fun h => q22)) (Tropic.fork q5 15 (fun h => Scale.v compileScale) (Tropic.fork q5 16 (fun h => q24) fun h => q25))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q27)
                       (Tropic.fork q5 19 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 22 (fun h => q6) fun h => q30)))) }) 1 (Ej 5) 25 rfl rfl
                     have q36 := Tropic.checked q5 ({ base := 25, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => Ej 5) fun h => Tropic.Step.cost q5 (Ej 5)))
                                                        (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q11) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q16) (Tropic.fork q5 7 (fun h =>
                                                        q18) fun h => q17)) (Tropic.fork q5 9 (fun h => q2) (Tropic.fork q5 10 (fun h => q19) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q15)
                       (Tropic.fork q5 13 (fun h => q21) fun h => q22)) (Tropic.fork q5 15 (fun h => Scale.v compileScale) (Tropic.fork q5 16 (fun h => q24) fun h => q25))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q27)
                       (Tropic.fork q5 19 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 22 (fun h => q6) fun h => q30)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))))) 25 rfl rfl
                     have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q35 q8 q9 _ q33 q36
                     have q38 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 6 rfl)
                     have q39 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 5) q11 q7) (@Iff.refl _) q38
                     let q40 := Tropic.Step.two q5
                     have q41 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => Ej 5) fun h => Tropic.Step.cost q5 (Ej 5)))
                                                           (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q11) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q16) (Tropic.fork q5 7
                                                           (fun h => q18) fun h => q17)) (Tropic.fork q5 9 (fun h => q2) (Tropic.fork q5 10 (fun h => q19) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h =>
                       q15) (Tropic.fork q5 13 (fun h => q21) fun h => q22)) (Tropic.fork q5 15 (fun h => Scale.v compileScale) (Tropic.fork q5 16 (fun h => q24) fun h => q25))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q27)
                       (Tropic.fork q5 19 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 22 (fun h => q6) fun h => q30)))) }) 3 q11 25 rfl rfl
                     have q42 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => Ej 5) fun h => Tropic.Step.cost q5 (Ej 5)))
                                                           (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q11) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q16) (Tropic.fork q5 7
                                                           (fun h => q18) fun h => q17)) (Tropic.fork q5 9 (fun h => q2) (Tropic.fork q5 10 (fun h => q19) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h =>
                       q15) (Tropic.fork q5 13 (fun h => q21) fun h => q22)) (Tropic.fork q5 15 (fun h => Scale.v compileScale) (Tropic.fork q5 16 (fun h => q24) fun h => q25))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q27)
                       (Tropic.fork q5 19 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 22 (fun h => q6) fun h => q30)))) }) 4 (Tropic.Step.cost q5 q11) 25 rfl rfl
                     have q43 := Tropic.Mag.weak _ _ _ q40 _ _ q41 _ _ q42 (Tropic.Step.cost_lb q5 q11) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q5 q12)
                     have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q12 q11 _ (@Tropic.spot_intro q5 _ 4 _ 25 rfl rfl) (@Tropic.Mag.rightMark q5 q12 q10 q11 q13)) _ q43
                     have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q12 _ (@Tropic.Mag.ofOne q5 _ _ q34)) _ q44
                     have q46 := Tropic.checked q5 ({ base := 25, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => Ej 5) fun h => Tropic.Step.cost q5 (Ej 5)))
                                                        (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q11) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q16) (Tropic.fork q5 7 (fun h =>
                                                        q18) fun h => q17)) (Tropic.fork q5 9 (fun h => q2) (Tropic.fork q5 10 (fun h => q19) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q15)
                       (Tropic.fork q5 13 (fun h => q21) fun h => q22)) (Tropic.fork q5 15 (fun h => Scale.v compileScale) (Tropic.fork q5 16 (fun h => q24) fun h => q25))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q27)
                       (Tropic.fork q5 19 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 22 (fun h => q6) fun h => q30)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))) 25 rfl rfl
                     have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q41 q39 q9 _ q45 q46
                     have q48 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 50 rfl)
                     have q49 := @Iff.mp _ (¬Tropic.Cmp q5 q11 (Ej 50) q7) (@Iff.refl _) q48
                     have q50 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 25 rfl rfl) _ _ q34 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q49) (@Tropic.Mag.rightMark q5 q12 _ _ (Tropic.Mag.rootMark q5 q12))
                     have q51 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => Ej 5) fun h => Tropic.Step.cost q5 (Ej 5)))
                                                           (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q11) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q16) (Tropic.fork q5 7
                                                           (fun h => q18) fun h => q17)) (Tropic.fork q5 9 (fun h => q2) (Tropic.fork q5 10 (fun h => q19) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h =>
                       q15) (Tropic.fork q5 13 (fun h => q21) fun h => q22)) (Tropic.fork q5 15 (fun h => Scale.v compileScale) (Tropic.fork q5 16 (fun h => q24) fun h => q25))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q27)
                       (Tropic.fork q5 19 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 22 (fun h => q6) fun h => q30)))) }) 5 (Ej 50) 25 rfl rfl
                     have q52 := Tropic.checked q5 ({ base := 25, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => Ej 5) fun h => Tropic.Step.cost q5 (Ej 5)))
                                                        (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q11) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q16) (Tropic.fork q5 7 (fun h =>
                                                        q18) fun h => q17)) (Tropic.fork q5 9 (fun h => q2) (Tropic.fork q5 10 (fun h => q19) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q15)
                       (Tropic.fork q5 13 (fun h => q21) fun h => q22)) (Tropic.fork q5 15 (fun h => Scale.v compileScale) (Tropic.fork q5 16 (fun h => q24) fun h => q25))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q27)
                       (Tropic.fork q5 19 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 22 (fun h => q6) fun h => q30)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 25 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) 25 rfl rfl
                     have q53 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q51 q49 q9 _ q50 q52
                     have q54 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q47) q53
                     have q57 := fun (q55 : ¬Tropic.Cmp q5 (Scale.v z.G) q11 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q5 q12 _ _ q54 (@Tropic.Mag.forceOut q5 _ q12 _ q7 _ q34 q11 _ q41 q55 q9 _ q45 q46))
                     have q58 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q11) (Classical.byContradiction q57)
                     have q59 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.G) q7 q16) (@Iff.refl _) q58
                     let q63 := Tropic.Step.zero q5
                     have q65 := fun (q62 : Tropic.Good q5 false false q2) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 q63 q2) (Iff.mp (@RTrop.lt z.G 0
                       (step b)) pos) (Tropic.Step.of_zero q5 q2 true q62)
                     have q68 := fun (q66 : Tropic.Good q5 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q5 true true q17) (Tropic.Op.ltNot q5 q63 q17) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q17 true q66)
                     have q71 := fun (q69 : ¬Tropic.Good q5 true false q2) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 q63 q2) (Iff.mp (@RTrop.lt z.G 0
                       (step b)) pos) (Tropic.Step.sign_cover _ _ q69)
                     have q74 := fun (q72 : ¬Tropic.Good q5 true false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q5 true true q17) (Tropic.Op.ltNot q5 q63 q17) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q72)
                     have q75 := Tropic.Step.prod_sign _ _ _ q20 rfl _ _ (Classical.byContradiction q71) (Classical.byContradiction q74)
                     let q76 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                     let q77 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                     let q78 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q77
                     let q79 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) q77
                     have q80 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q77
                     have q81 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q2 _ _ _ 1 q80
                     have q82 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 rfl
                     have q83 := Tropic.X.NF.mul q5 q2 q15 q21 q76 q78 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q79) (@Eq.refl (Hy ℝ) q21) (Tropic.X.NF.atom q5 q2) (Tropic.X.NF.atom q5 q15) q82
                     have q85 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q81 rfl
                     let q86 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                     have q87 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q86
                     have q88 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q2 _ _ _ 1 q87
                     have q89 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q88 rfl
                     let q90 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) q86)
                     have q91 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q79) q90
                     have q92 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q85 q89 q91
                     have q93 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q94 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q86)
                     have q95 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q93 q94
                     have q96 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q11 q15) (Tropic.X.NF.atom q5 q11) (Tropic.X.NF.atom q5 q15) q95
                     have q97 := Tropic.X.NF.mul _ q2 q16 q19 _ _ _ (@Eq.refl (Hy ℝ) q19) (Tropic.X.NF.atom q5 q2) q96 q92
                     have q107 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => Ej 5) fun h => Tropic.Step.cost q5 (Ej 5)))
                                                            (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q11) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q16) (Tropic.fork q5 7
                                                            (fun h => q18) fun h => q17)) (Tropic.fork q5 9 (fun h => q2) (Tropic.fork q5 10 (fun h => q19) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h =>
                       q15) (Tropic.fork q5 13 (fun h => q21) fun h => q22)) (Tropic.fork q5 15 (fun h => Scale.v compileScale) (Tropic.fork q5 16 (fun h => q24) fun h => q25))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q27)
                       (Tropic.fork q5 19 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 22 (fun h => q6) fun h => q30)))) }) 12 q15 25 rfl rfl
                     have q108 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q12)
                     have q112 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => Ej 5) fun h => Tropic.Step.cost q5 (Ej 5)))
                                                            (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q11) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q16) (Tropic.fork q5 7
                                                            (fun h => q18) fun h => q17)) (Tropic.fork q5 9 (fun h => q2) (Tropic.fork q5 10 (fun h => q19) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h =>
                       q15) (Tropic.fork q5 13 (fun h => q21) fun h => q22)) (Tropic.fork q5 15 (fun h => Scale.v compileScale) (Tropic.fork q5 16 (fun h => q24) fun h => q25))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q27)
                       (Tropic.fork q5 19 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 22 (fun h => q6) fun h => q30)))) }) 9 q2 25 rfl rfl
                     have q113 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => Ej 5) fun h => Tropic.Step.cost q5 (Ej 5)))
                                                            (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q11) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q16) (Tropic.fork q5 7
                                                            (fun h => q18) fun h => q17)) (Tropic.fork q5 9 (fun h => q2) (Tropic.fork q5 10 (fun h => q19) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h =>
                       q15) (Tropic.fork q5 13 (fun h => q21) fun h => q22)) (Tropic.fork q5 15 (fun h => Scale.v compileScale) (Tropic.fork q5 16 (fun h => q24) fun h => q25))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q27)
                       (Tropic.fork q5 19 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 22 (fun h => q6) fun h => q30)))) }) 6 q16 25 rfl rfl
                     have q114 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => Ej 5) fun h => Tropic.Step.cost q5 (Ej 5)))
                                                            (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q11) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q16) (Tropic.fork q5 7
                                                            (fun h => q18) fun h => q17)) (Tropic.fork q5 9 (fun h => q2) (Tropic.fork q5 10 (fun h => q19) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h =>
                       q15) (Tropic.fork q5 13 (fun h => q21) fun h => q22)) (Tropic.fork q5 15 (fun h => Scale.v compileScale) (Tropic.fork q5 16 (fun h => q24) fun h => q25))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q27)
                       (Tropic.fork q5 19 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 22 (fun h => q6) fun h => q30)))) }) 10 q19 25 rfl rfl
                     let q123 := Tropic.Mag.join q5 q10 (Scale.v (EjS 6))
                     have q124 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q123)
                     have q125 := Tropic.Mag.marked _ _ _ _ _ q31 (Tropic.Mag.rightMark _ _ _ _ q124)
                     have q126 := Tropic.Mag.plus _ _ _ _ q125 _ (@Tropic.Mag.weak q5 _ q123 q40 _ _ q35 _ _ q31 (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.twoMark q5 q123))
                     have q127 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q34)) _ q126
                     have q128 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q35 q8 q9 _ q127 q36
                     have q129 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q41 q39 q9 _ (@Tropic.Mag.weak q5 _ q123 _ q11 _ q41 q7 _ q34 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q39) (@Tropic.Mag.rightMark q5 q123 q10 _
                       (Tropic.Mag.rootMark q5 q123))) (@Tropic.checked q5 _ _ 25 rfl rfl)
                     have q134 := Tropic.Op.scaleMul q5 40 q15 q24 1 40 rfl (Tropic.Op.castRow q5 40)
                     have q135 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) q80 rfl
                     have q136 := Tropic.X.NF.scale q5 q15 q24 q78 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨40, 0, 0⟩) q77) 0 40 39 0 rfl q134 (Tropic.X.NF.atom q5 q15) q135
                     have q138 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 39⟩) (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) q80 rfl
                     have q143 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => Ej 5) fun h => Tropic.Step.cost q5 (Ej 5)))
                                                            (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q11) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q16) (Tropic.fork q5 7
                                                            (fun h => q18) fun h => q17)) (Tropic.fork q5 9 (fun h => q2) (Tropic.fork q5 10 (fun h => q19) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h =>
                       q15) (Tropic.fork q5 13 (fun h => q21) fun h => q22)) (Tropic.fork q5 15 (fun h => Scale.v compileScale) (Tropic.fork q5 16 (fun h => q24) fun h => q25))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q27)
                       (Tropic.fork q5 19 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 22 (fun h => q6) fun h => q30)))) }) 16 q24 25 rfl rfl
                     have q144 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => Ej 5) fun h => Tropic.Step.cost q5 (Ej 5)))
                                                            (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q11) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q16) (Tropic.fork q5 7
                                                            (fun h => q18) fun h => q17)) (Tropic.fork q5 9 (fun h => q2) (Tropic.fork q5 10 (fun h => q19) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h =>
                       q15) (Tropic.fork q5 13 (fun h => q21) fun h => q22)) (Tropic.fork q5 15 (fun h => Scale.v compileScale) (Tropic.fork q5 16 (fun h => q24) fun h => q25))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q27)
                       (Tropic.fork q5 19 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 22 (fun h => q6) fun h => q30)))) }) 17 q25 25 rfl rfl
                     have q149 := fun (q147 : Tropic.Good q5 false false q27) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q27) (¬Tropic.Good q5 true true q27) (Tropic.Op.ltNot q5 q63 q27) (@Iff.mp _ _ (@RTrop.lt _ _ _)
                       (@And.left _ _ (@tape_size z qi1 m p))) (Tropic.Step.of_zero q5 q27 true q147)
                     have q158 := fun (q156 : ¬Tropic.Cmp q5 (Scale.v compileScale) q7 q27) => @Iff.mp _ (¬¬Grow (Scale.v compileScale) 1 q27) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@tape_size z qi1 m p))) (@Iff.mpr _ _
                       (@Iff.refl _) q156)
                     have q162 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                     have q163 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q2 _ _ _ 1 q162
                     have q164 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q163 rfl
                     have q165 := Tropic.X.NF.mul q5 q2 q6 q30 q76 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q5))))) (@Eq.refl (Hy ℝ) q30) (Tropic.X.NF.atom q5 q2) (Tropic.X.NF.atom q5 q6) q164
                     have q166 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q5)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q168 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                     have q169 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q2 _ _ _ 1 q168
                     have q170 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q169 rfl
                     have q171 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
                       (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1)
                       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
                     have q172 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q170 q164 q171
                     let q173 := Tropic.Op.sub q5 q6 q17
                     let q174 := Tropic.Op.mul q5 q2 q173
                     have q175 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q176 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q5))))
                     have q177 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q175 q176
                     have q178 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q6 q17) (Tropic.X.NF.atom q5 q6) (Tropic.X.NF.atom q5 q17) q177
                     have q179 := Tropic.X.NF.mul _ q2 _ q174 _ _ _ (@Eq.refl (Hy ℝ) q174) (Tropic.X.NF.atom q5 q2) q178 q172
                     have q180 := @Iff.mp _ (Tropic.Good q5 false false q173) (Tropic.Op.eqSub q5 q6 q17) (And.left (And.right (Ej_trigger 5)))
                     have q181 := Tropic.Step.of_zero _ _ false (Tropic.Step.prod_right _ q2 _ q174 rfl q180)
                     have q182 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q5)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q183 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
                       (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
                     have q184 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q182 q183
                     have q186 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q169 rfl
                     have q187 := Tropic.X.NF.mul q5 q2 q17 q20 q76 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q5))))) (@Eq.refl (Hy ℝ) q20) (Tropic.X.NF.atom q5 q2) (Tropic.X.NF.atom q5 q17) q186
                     have q188 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q5)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q191 := fun (q161 : ¬Tropic.Promo q5 true q20 q30) => have q167 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q165 q161) q166 :); have q185 := (Tropic.X.D.plus _ _ _ _ _ _ q167
                       (Tropic.X.D.good _ _ q20 _ _ _ q179 q181) q184 :); have q189 := (Tropic.Step.sign_zero _ _ q75 (Tropic.X.D.doneNeg _ _ _ _ _ q185 q187 q188) :); (Tropic.Step.prod_nz q5 q2 q17 q20 (@Eq.refl (Hy ℝ) q20) q65 q68 q189 :)
                     have q192 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q191)
                     have q194 := fun (q160 : Tropic.Good q5 false false q6) => Tropic.Step.cmp_link _ q40 _ _ q192 (Tropic.Step.prod_nz q5 q2 q17 q20 rfl q65 q68) (Tropic.Step.prod_right q5 q2 q6 q30 rfl q160)
                     have q195 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => Ej 5) fun h => Tropic.Step.cost q5 (Ej 5)))
                                                            (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q11) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q16) (Tropic.fork q5 7
                                                            (fun h => q18) fun h => q17)) (Tropic.fork q5 9 (fun h => q2) (Tropic.fork q5 10 (fun h => q19) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h =>
                       q15) (Tropic.fork q5 13 (fun h => q21) fun h => q22)) (Tropic.fork q5 15 (fun h => Scale.v compileScale) (Tropic.fork q5 16 (fun h => q24) fun h => q25))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q27)
                       (Tropic.fork q5 19 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 22 (fun h => q6) fun h => q30)))) }) 22 q6 25 rfl rfl
                     have q196 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => Ej 5) fun h => Tropic.Step.cost q5 (Ej 5)))
                                                            (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q11) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q16) (Tropic.fork q5 7
                                                            (fun h => q18) fun h => q17)) (Tropic.fork q5 9 (fun h => q2) (Tropic.fork q5 10 (fun h => q19) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h =>
                       q15) (Tropic.fork q5 13 (fun h => q21) fun h => q22)) (Tropic.fork q5 15 (fun h => Scale.v compileScale) (Tropic.fork q5 16 (fun h => q24) fun h => q25))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q27)
                       (Tropic.fork q5 19 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 22 (fun h => q6) fun h => q30)))) }) 21 (Tropic.Step.cost q5 q6) 25 rfl rfl
                     let q197 := Tropic.Mag.join q5 q40 q6
                     have q198 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q197)
                     have q199 := Tropic.Mag.weak _ _ _ q40 _ _ q195 _ _ q196 (Tropic.Step.cost_lb q5 q6) q194 q198
                     have q200 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q6 _ (@Tropic.spot_intro q5 _ 21 _ 25 rfl rfl) (@Tropic.Mag.rightMark q5 _ q40 q6 (@Tropic.Mag.rootMark q5 _))) _ q199
                     have q201 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q34)) _ q200
                     have q202 := Tropic.Mag.ofUnit _ _ q197 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofMul q5 _ q2 _ q112 q17 _ (@Tropic.spot_intro q5 _ 8 q17 25 rfl rfl) q20 _ (@Tropic.spot_intro q5 _ 11 q20 25 (@Eq.refl
                       (Hy ℝ) q20) rfl) (@Eq.refl (Hy ℝ) q20) (Tropic.Step.prod_nz q5 q2 q17 q20 rfl q65 q68)))
                     have q203 := Tropic.Mag.plus _ _ _ _ q202 _ (@Tropic.Mag.weak q5 _ q197 q40 q20 _ (@Tropic.spot_intro q5 _ 11 q20 25 (@Eq.refl (Hy ℝ) q20) rfl) q30 _ (@Tropic.spot_intro q5 _ 23 q30 25 (@Eq.refl (Hy ℝ) q30) rfl) q192
                       (Tropic.Step.prod_nz q5 q2 q17 q20 rfl q65 q68) q198)
                     have q204 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q197 _ (@Tropic.Mag.ofMul q5 _ q2 _ q112 q6 _ q195 q30 _ (@Tropic.spot_intro q5 _ 23 q30 25 (@Eq.refl (Hy ℝ) q30) rfl) (@Eq.refl (Hy ℝ) q30)
                       (@Tropic.Step.cmp_link q5 q40 q20 q30 q192 (Tropic.Step.prod_nz q5 q2 q17 q20 rfl q65 q68)))) _ q203
                     have q205 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => Ej 5) fun h => Tropic.Step.cost q5 (Ej 5)))
                                                            (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q11) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q16) (Tropic.fork q5 7
                                                            (fun h => q18) fun h => q17)) (Tropic.fork q5 9 (fun h => q2) (Tropic.fork q5 10 (fun h => q19) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h =>
                       q15) (Tropic.fork q5 13 (fun h => q21) fun h => q22)) (Tropic.fork q5 15 (fun h => Scale.v compileScale) (Tropic.fork q5 16 (fun h => q24) fun h => q25))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q27)
                       (Tropic.fork q5 19 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 22 (fun h => q6) fun h => q30)))) }) 8 q17 25 rfl rfl
                     have q206 := @Iff.mp _ (¬Tropic.Cmp q5 q40 q17 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                     have q207 := Tropic.checked q5 ({ base := 25, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => Ej 5) fun h => Tropic.Step.cost q5 (Ej 5)))
                                                         (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q11) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q16) (Tropic.fork q5 7 (fun h =>
                                                         q18) fun h => q17)) (Tropic.fork q5 9 (fun h => q2) (Tropic.fork q5 10 (fun h => q19) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h => q15)
                       (Tropic.fork q5 13 (fun h => q21) fun h => q22)) (Tropic.fork q5 15 (fun h => Scale.v compileScale) (Tropic.fork q5 16 (fun h => q24) fun h => q25))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q27)
                       (Tropic.fork q5 19 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 22 (fun h => q6) fun h => q30)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21)))
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot
                       (Nat.pow 25 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 23)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 8)))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))))) 25 rfl rfl
                     have q208 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q205 q206 q9 _ (Tropic.Mag.plus _ _ _ _ q201 _ q204) q207
                     have q211 := fun (q209 : Tropic.Good q5 false false q22) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q209)
                     have q218 := fun (q159 : Tropic.Cmp q5 q40 q22 q7) => have q212 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 14 q22 25 rfl rfl) _ _ q34 q159 q211 q198 :); have q213 := (Tropic.Mag.plus _ _ _ _
                       (@Tropic.Mag.ofUnit q5 _ q197 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q34))) _ q212 :); have q214 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 14 q22 25 rfl rfl) _ q213
                       (@Tropic.checked q5 _ _ 25 rfl rfl) :); have q215 := (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ q34 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) q214 :);
                       have q216 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q35 q8 q9 _ q215 (@Tropic.checked q5 _ _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q208 q216) :)
                     have q219 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => Ej 5) fun h => Tropic.Step.cost q5 (Ej 5)))
                                                            (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q11) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q16) (Tropic.fork q5 7
                                                            (fun h => q18) fun h => q17)) (Tropic.fork q5 9 (fun h => q2) (Tropic.fork q5 10 (fun h => q19) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h =>
                       q15) (Tropic.fork q5 13 (fun h => q21) fun h => q22)) (Tropic.fork q5 15 (fun h => Scale.v compileScale) (Tropic.fork q5 16 (fun h => q24) fun h => q25))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q27)
                       (Tropic.fork q5 19 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 22 (fun h => q6) fun h => q30)))) }) 14 q22 25 rfl rfl
                     have q220 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => Ej 5) fun h => Tropic.Step.cost q5 (Ej 5)))
                                                            (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q11) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q16) (Tropic.fork q5 7
                                                            (fun h => q18) fun h => q17)) (Tropic.fork q5 9 (fun h => q2) (Tropic.fork q5 10 (fun h => q19) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h =>
                       q15) (Tropic.fork q5 13 (fun h => q21) fun h => q22)) (Tropic.fork q5 15 (fun h => Scale.v compileScale) (Tropic.fork q5 16 (fun h => q24) fun h => q25))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q27)
                       (Tropic.fork q5 19 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 22 (fun h => q6) fun h => q30)))) }) 15 (Scale.v compileScale) 25 rfl rfl
                     have q221 := Tropic.Mag.weak _ _ _ q40 _ _ q219 _ _ q220 (Tropic.Step.cost_ub _ _ q218) q211 (Tropic.Mag.twoMark q5 q123)
                     have q222 := Tropic.Mag.plus _ _ _ _ q221 _ (@Tropic.Mag.weak q5 _ q123 _ _ _ q220 q7 _ q34 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q5 q40 q22 _ (Tropic.Step.cost_ub _ _ q218) q211)
                       (Tropic.Mag.rightMark _ _ _ _ q124))
                     have q223 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q123 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q34))) _ q222
                     have q224 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 14 q22 25 rfl rfl) _ q223 (@Tropic.checked q5 _ _ 25 rfl rfl)
                     have q225 := Tropic.Mag.weak _ _ _ _ _ _ q34 _ _ (@Tropic.spot_intro q5 _ 18 q27 25 rfl rfl) (Classical.byContradiction q158) q9 q224
                     have q226 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q123 _ q11 _ q41 q7 _ q34 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q39) (@Tropic.Mag.rightMark q5 q123 q10 _
                       (Tropic.Mag.rootMark q5 q123))) _ q225
                     have q239 := fun (q237 : ¬Tropic.Good q5 true false q27) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q27) (¬Tropic.Good q5 true true q27) (Tropic.Op.ltNot q5 q63 q27) (@Iff.mp _ _ (@RTrop.lt _ _ _)
                       (@And.left _ _ (@tape_size z qi1 m p))) (Tropic.Step.sign_cover _ _ q237)
                     have q247 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                     have q248 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q27 _ _ _ 1 q247
                     have q249 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q248 (@Eq.refl Bool true)
                     have q250 := Tropic.X.NF.mul _ q27 _ q28 _ _ _ (Tropic.Op.divRow q5 q27 q24) (Tropic.X.NF.atom q5 q27) (Tropic.X.NF.atom q5 q25) q249
                     have q251 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q252 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q27 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
                       (Tropic.X.NF.setup q5) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
                     have q253 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q251 q252
                     have q254 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q28 q2) q250 (Tropic.X.NF.atom q5 q2) q253
                     have q255 := Tropic.Op.leSub q5 q28 q2
                     have q256 := Iff.mp (@RTrop.le _ _ _) lb
                     have q257 := (Iff.mp q255 (by exact_mod_cast q256) : (Tropic.Good q5 true true (Tropic.Op.sub q5 q28 q2)))
                     have q258 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                     have q259 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q27 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q5)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q260 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q251 q259 q258
                     have q261 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q28 _ _ _ q254 q257) q260
                     have q263 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q264 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q27 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
                       (Tropic.X.NF.setup q5) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
                     have q265 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q251 q264
                     have q267 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q27 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q5)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q278 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) q86) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q279 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q79)
                     have q280 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q278 q279
                     have q282 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q285 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q287 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q282 q278 q258
                     have q289 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) q86))
                     have q290 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q282 q289
                     let q291 := Tropic.Op.mul q5 q2 (Tropic.Op.sub q5 q6 q11)
                     have q292 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q293 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                       (Tropic.X.NF.setup q5))))
                     have q294 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q292 q293
                     have q295 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q6 q11) (Tropic.X.NF.atom q5 q6) (Tropic.X.NF.atom q5 q11) q294
                     have q296 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q88 rfl
                     have q297 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
                       (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) q86))
                     have q298 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q164 q296 q297
                     have q299 := Tropic.X.NF.mul _ q2 _ q291 _ _ _ (@Eq.refl (Hy ℝ) q291) (Tropic.X.NF.atom q5 q2) q295 q298
                     have q300 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q6 q11)) (Tropic.Op.leSub q5 q6 q11) (@And.left _ _ (@Ej_trigger _))
                     have q301 := Tropic.Step.prod_sign _ _ _ q291 (@Eq.refl (Hy ℝ) q291) _ _ (Classical.byContradiction q71) q300
                     have q302 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) q86) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q303 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q166 q302 q258
                     have q304 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q20 true _ _ q299 q301) q303
                     have q305 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
                       (Tropic.X.NF.setup q5) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) q90
                     have q306 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q184 q305
                     have q307 := Tropic.X.D.plus _ _ _ _ _ _ q304 (Tropic.X.D.good _ _ q20 _ _ _ q179 q181) q306
                     have q308 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q302 q183
                     have q319 := fun (q317 : Tropic.Good q5 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q317)
                     have q323 := Tropic.spot_intro q5 ({ base := 25, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => Ej 5) fun h => Tropic.Step.cost q5 (Ej 5)))
                                                            (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q11) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q16) (Tropic.fork q5 7
                                                            (fun h => q18) fun h => q17)) (Tropic.fork q5 9 (fun h => q2) (Tropic.fork q5 10 (fun h => q19) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h =>
                       q15) (Tropic.fork q5 13 (fun h => q21) fun h => q22)) (Tropic.fork q5 15 (fun h => Scale.v compileScale) (Tropic.fork q5 16 (fun h => q24) fun h => q25))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q27)
                       (Tropic.fork q5 19 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 22 (fun h => q6) fun h => q30)))) }) 7 q18 25 rfl rfl
                     have q327 := fun (q316 : Tropic.Cmp q5 q40 q18 q7) => have q320 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 7 q18 25 rfl rfl) _ _ q34 q316 q319 (Tropic.Mag.rootMark q5 q40) :);
                       have q321 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q40 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q34))) _ q320 :); have q322 := (Tropic.Mag.forceMark _ _ _ _ _
                       (@Tropic.spot_intro q5 _ 7 q18 25 rfl rfl) _ q321 (@Tropic.checked q5 _ _ 25 rfl (@Eq.refl Bool true)) :); have q324 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q323 q322) _
                       (@Tropic.Mag.weak q5 _ q40 q40 q17 _ q205 q18 _ q323 (@Tropic.Step.cost_lb q5 q17) q68 (Tropic.Mag.rootMark q5 q40)) :); have q325 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q40 _
                       (@Tropic.Mag.ofOne q5 _ _ q34)) _ q324 :); have q326 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q205 q206 q9 _ q325 (@Tropic.checked q5 _ _ 25 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q326 :)
                     have q328 := Tropic.Mag.weak _ _ _ q40 _ _ (@Tropic.spot_intro q5 _ 7 q18 25 rfl rfl) _ _ q205 (Tropic.Step.cost_ub _ _ q327) q319 (Tropic.Mag.twoMark q5 q12)
                     have q329 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.scaleLB q5 _ q12 q17 _ (@Tropic.spot_intro q5 _ 7 q18 25 rfl rfl)) _ q328
                     have q330 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q12 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q34))) _ q329
                     have q331 := Tropic.Mag.ofUnit _ _ q12 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofMul q5 _ q2 _ q112 q17 _ q205 q20 _ (@Tropic.spot_intro q5 _ 11 q20 25 (@Eq.refl (Hy ℝ) q20) rfl) (@Eq.refl (Hy ℝ) q20)
                       (Tropic.Step.prod_nz q5 q2 q17 q20 rfl q65 q68)))
                     have q336 := fun (q1 : ¬¬Scale.Tiny (EjS 6) q2) => have q131 := (fun (q130 : ¬¬Grow (Scale.v (EjS 6)) 1 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q130) :); have q132 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (EjS 6)) q7 q2)
                       (@Iff.refl _) (Classical.byContradiction q131) :); have q284 := (fun (q84 : Tropic.Promo q5 true q20 q21) => have q100 := (Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q84)
                       (Tropic.Step.prod_nz q5 q2 q17 q20 rfl q65 q68) :); have q105 := (fun (q103 : Tropic.Good q5 false false q15) => Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q84)
                       (Tropic.Step.prod_nz q5 q2 q17 q20 rfl q65 q68) (Tropic.Step.prod_right q5 q2 q15 q21 rfl q103) :); have q106 := (Tropic.X.G.lower _ _ _ (XRTrop.val z.G (Scale.res z.G q11)) rfl q105 :);
                       have q109 := (Tropic.Mag.weak q5 ({ base := 25, env := Tropic.fork q5 11 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => Ej 5) fun h => Tropic.Step.cost q5 (Ej 5)))
                                                             (Tropic.fork q5 3 (fun h => q11) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q11) fun h => Ej 50))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q16) (Tropic.fork q5 7
                                                             (fun h => q18) fun h => q17)) (Tropic.fork q5 9 (fun h => q2) (Tropic.fork q5 10 (fun h => q19) fun h => q20)))) (Tropic.fork q5 17 (Tropic.fork q5 14 (Tropic.fork q5 12 (fun h =>
                       q15) (Tropic.fork q5 13 (fun h => q21) fun h => q22)) (Tropic.fork q5 15 (fun h => Scale.v compileScale) (Tropic.fork q5 16 (fun h => q24) fun h => q25))) (Tropic.fork q5 20 (Tropic.fork q5 18 (fun h => q27)
                       (Tropic.fork q5 19 (fun h => q28) fun h => q29)) (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 22 (fun h => q6) fun h => q30)))) }) q12 (Scale.v z.G) q7 (Tropic.Pack.spot (Nat.pow 25 0)) q34 q15
                       (Tropic.Pack.spot (Nat.pow 25 12)) q107 q106 q9 q108 :); have q110 := (Tropic.Mag.ofUnit _ _ q12 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofMul q5 _ q2 _ (@Tropic.spot_intro q5 _ 9 q2 25 rfl rfl) q15 _ q107 q21 _
                       (@Tropic.spot_intro q5 _ 13 q21 25 (@Eq.refl (Hy ℝ) q21) rfl) (@Eq.refl (Hy ℝ) q21) q100)) :); have q121 := (fun (q98 : Tropic.Promo q5 false q21 q19) => have q102 := (fun (q99 : Tropic.Good q5 false false q16) =>
                       Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q98) q100 (Tropic.Step.prod_right q5 q2 q16 q19 rfl q99) :); have q111 := (Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q98) q100 :);
                       have q115 := (Tropic.Mag.ofMul _ _ _ _ q112 _ _ q113 _ _ q114 (@Eq.refl (Hy ℝ) q19) q111 :); have q116 := (Tropic.Mag.weak _ _ _ q40 _ _ (@Tropic.spot_intro q5 _ 13 q21 25 (@Eq.refl (Hy ℝ) q21) rfl) _ _ q114
                       (Tropic.Step.promo_cmp _ _ _ _ q98) q100 (Tropic.Mag.twoMark q5 q12) :); have q117 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q115) _ q116 :); have q118 := (Tropic.Mag.plus _ _ _ _
                       (Tropic.Mag.plus _ _ _ _ q109 _ q110) _ q117 :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 6 q16 25 rfl rfl) _ _ q34 q59 q102 _ q118 (@Tropic.checked q5 _ _ 25 rfl rfl) :);
                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q54 q119) :) :); have q141 := (fun (q133 : ¬Tropic.Cmp q5 q40 q15 q24) => have q137 := (Tropic.X.D.small q5 false q15 false q24 (@Cash.Proof.leaf (Hy ℝ)
                       (Tropic.X.NF.setup q5) (⟨40, 0, 0⟩) q77) q136 q133 :); have q139 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q137 q138) (Tropic.X.NF.atom q5 q15) :); (Tropic.Step.cmp_link _ q40 _ _
                       (Tropic.Step.promo_cmp _ _ _ _ q84) (Tropic.Step.prod_nz q5 q2 q17 q20 rfl q65 q68) (Tropic.Step.prod_right q5 q2 q15 q21 rfl q139) :) :); have q142 := (Tropic.Step.cmp_link _ _ _ _
                       (Classical.byContradiction q141) q105 :); have q145 := (Tropic.Mag.ofInv _ _ _ _ q143 _ _ q144 (@Eq.refl (Hy ℝ) q25) q142 :); have q146 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q123 _
                       (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q34))) _ (Tropic.Mag.ofUnit _ _ q123 _ q145) :); have q152 := (fun (q150 : Tropic.Good q5 false false q25) => Tropic.Step.cmp_link _ _ _ _
                       (Classical.byContradiction q141) q105 (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q24 q25 (@Eq.refl (Hy ℝ) q25) _ _) q150) :); have q153 := (Tropic.Step.prod_nz q5 q27 q25 q28 (Tropic.Op.divRow q5 q27 q24) q149 q152 :);
                       have q154 := (Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q5 _ 18 q27 25 rfl rfl) _ _ q144 _ _ (@Tropic.spot_intro q5 _ 19 q28 25 rfl rfl) (Tropic.Op.divRow q5 q27 q24) q153 :);
                       have q155 := (Tropic.Mag.ofUnit _ _ q123 _ (Tropic.Mag.negUnit _ _ _ q154) :); have q227 := (Tropic.Mag.plus _ _ _ _ q146 _ (Tropic.Mag.plus _ _ _ _ q155 _ q226) :); have q228 := (Tropic.Mag.ofUnit _ _ q123 _
                       (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofMul q5 _ q2 _ q112 q15 _ q107 q21 _ (@Tropic.spot_intro q5 _ 13 q21 25 (@Eq.refl (Hy ℝ) q21) rfl) (@Eq.refl (Hy ℝ) q21) q100)) :);
                       have q229 := (Tropic.Mag.plus _ _ _ _ q228 _ (@Tropic.Mag.ofUnit q5 _ q123 _ (@Tropic.Mag.ofMul q5 _ q2 _ q112 q11 _ q41 q29 _ (@Tropic.spot_intro q5 _ 20 q29 25 rfl rfl) rfl
                       (@Tropic.Step.prod_nz q5 q2 q11 q29 rfl q65 (Tropic.Step.cmp_z _ _ _ _ q39)))) :); have q234 := (fun (q230 : ¬Tropic.Cmp q5 q40 q24 q15) => have q231 := (Tropic.X.D.small q5 false q24 false q15 q78
                       (Tropic.X.NF.atom q5 q15) q230 :); have q232 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q231 q135) q136 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q141) q105 q232 :) :);
                       have q235 := (Tropic.Mag.weak _ _ _ _ _ _ q143 _ _ q107 (Classical.byContradiction q234) q142 (Tropic.Mag.twoMark q5 q123) :); have q242 := (fun (q240 : ¬Tropic.Good q5 true false q15) =>
                       have q241 := (Tropic.Step.prod_sign _ _ q15 q21 rfl _ true (Classical.byContradiction q71) (Tropic.Step.sign_cover _ _ q240) :); (Tropic.Step.promo_sign _ _ _ _ q84 q241 :) :);
                       have q243 := (Tropic.X.D.good q5 true q24 false q15 q78 (Tropic.X.NF.atom q5 q15) (Classical.byContradiction q242) :); have q244 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q243 q135) q136 :);
                       have q245 := (Iff.mpr (Tropic.Step.inv_good q5 q24 q25 rfl true false) q244 :); have q246 := (Tropic.Step.prod_sign q5 q27 q25 q28 (Tropic.Op.divRow q5 q27 q24) false false (Classical.byContradiction q239) q245 :);
                       have q270 := (fun (q236 : ¬Tropic.Cmp q5 q40 q28 q2) => have q262 := (Tropic.X.D.small q5 true q28 true q2 q76 (Tropic.X.NF.atom q5 q2) q236 :); have q266 := (Tropic.X.D.plus _ _ _ _ _ _
                       (Tropic.X.D.negate _ _ _ _ _ q262 q263) q261 q265 :); have q268 := (Tropic.Step.sign_zero _ _ q246 (Tropic.X.D.doneNeg _ _ _ _ _ q266 q250 q267) :); (Tropic.Step.prod_nz q5 q27 q25 q28
                       (Tropic.Op.divRow q5 q27 q24) q149 q152 q268 :) :); have q271 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 19 q28 25 rfl rfl) _ _ q112 (Classical.byContradiction q270) q153 (Tropic.Mag.twoMark q5 q123) :);
                       have q276 := (fun (q122 : Tropic.Promo q5 true q21 q29) => have q272 := (Tropic.Mag.plus _ _ _ _ q271 _ (@Tropic.Mag.weak q5 _ q123 q40 q21 _ (@Tropic.spot_intro q5 _ 13 q21 25 (@Eq.refl (Hy ℝ) q21) rfl) q29 _
                       (@Tropic.spot_intro q5 _ 20 q29 25 rfl rfl) (@Tropic.Step.promo_cmp q5 q21 q29 _ q122) q100 (Tropic.Mag.twoMark q5 q123)) :); have q273 := (Tropic.Mag.plus _ _ _ _ q229 _ (Tropic.Mag.plus _ _ _ _ q235 _ q272) :);
                       have q274 := (Tropic.Mag.forceOut _ _ _ _ _ _ q112 _ _ q34 q132 q65 _ (Tropic.Mag.plus _ _ _ _ q227 _ q273) (@Tropic.checked q5 _ _ 25 rfl (@Eq.refl Bool true)) :); have q275 := (Tropic.Mag.joinOut _ _ _ _
                       (Tropic.Mag.joinOut _ _ _ _ q128 q129) q274 :); (Tropic.Mag.finish _ _ q275 :) :); have q277 := (Tropic.X.D.lack _ _ _ _ _ (@Tropic.X.NF.mul q5 q2 q11 q29 q76 _ q90 rfl (Tropic.X.NF.atom q5 q2)
                       (Tropic.X.NF.atom q5 q11) q89) q276 :); have q281 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q97 q121) (Tropic.X.D.negate _ _ _ _ _ q277 q278) q280 :); (Tropic.Step.promo_sign _ _ _ _ q84
                       (Tropic.X.D.doneNeg _ _ _ _ _ q281 q83 q282) :) :); have q286 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q83 q284) q285 :); have q312 := (fun (q61 : ¬Tropic.Promo q5 true q20 q19) =>
                       have q288 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q97 q61) q287 :); have q309 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q286 q288 q290) q307 q308 :);
                       have q310 := (Tropic.Step.sign_zero _ _ q75 (Tropic.X.D.doneNeg _ _ _ _ _ q309 q187 q188) :); (Tropic.Step.prod_nz q5 q2 q17 q20 (@Eq.refl (Hy ℝ) q20) q65 q68 q310 :) :); have q313 := (Tropic.Step.promo_cmp _ _ _ _
                       (Classical.byContradiction q312) :); have q315 := (fun (q60 : Tropic.Good q5 false false q16) => Tropic.Step.cmp_link _ q40 _ _ q313 (Tropic.Step.prod_nz q5 q2 q17 q20 rfl q65 q68)
                       (Tropic.Step.prod_right q5 q2 q16 q19 rfl q60) :); have q332 := (Tropic.Mag.plus _ _ _ _ q331 _ (@Tropic.Mag.weak q5 _ q12 q40 q20 _ (@Tropic.spot_intro q5 _ 11 q20 25 (@Eq.refl (Hy ℝ) q20) rfl) q19 _ q114 q313
                       (Tropic.Step.prod_nz q5 q2 q17 q20 rfl q65 q68) (Tropic.Mag.twoMark q5 q12)) :); have q333 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q12 _ (@Tropic.Mag.ofMul q5 _ q2 _ q112 q16 _ q113 q19 _ q114 (@Eq.refl
                       (Hy ℝ) q19) (@Tropic.Step.cmp_link q5 q40 q20 q19 q313 (Tropic.Step.prod_nz q5 q2 q17 q20 rfl q65 q68)))) _ q332 :); have q334 := (Tropic.Mag.forceOut _ _ _ _ _ _
                       (@Tropic.spot_intro q5 _ 6 q16 25 rfl rfl) _ _ q34 q59 q315 _ (Tropic.Mag.plus _ _ _ _ q330 _ q333) (@Tropic.checked q5 _ _ 25 rfl (@Eq.refl Bool true)) :);
                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q54 q334) :)
                     exact Classical.byContradiction q336)⟩
  have k := (d.safe_iff p.base b.s.lo).mp b.safe_s_lo
  unfold step left at pos ⊢
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := Input.instLightGMarks z
   let q3 := b.n.lo
   let q4 := 1 - b.tilt
   let q5 := q4 * Sub.dim q3
   let q6 := B d (base p) q3 + q5
   let q7 := q4 * Sub.dim b.s.lo
   let q8 := B d (base p) b.s.lo + q7
   let q9 := Scale.R.val (q6 - q8)
   have q10 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
   let q13 := Ej 5
   let q14 := Tropic.Step.one q12
   have q15 := @Iff.mp _ (¬Tropic.Cmp q12 (Ej 0) q13 q14) (@Iff.refl _) q10
   have q16 := Tropic.Step.cmp_link q12 (Scale.v compileScale) q13 q14 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q15)
   let q17 := Tropic.Step.cost q12 (Scale.v compileScale)
   let q18 := Scale.R.val q6 - Scale.R.val q8
   let q19 := Scale.R.val (dim (base p).X)
   let q20 := Scale.R.val (B d (base p) b.s.lo)
   let q21 : (Tropic.Basis q12) := { base := 7, env := Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q17) fun h => q14) (Tropic.fork q12 2 (fun h => Scale.v compileScale) fun h => q13)) (Tropic.fork q12 5
     (Tropic.fork q12 4 (fun h => Tropic.Step.cost q12 q13) fun h => Ej 14) (Tropic.fork q12 6 (fun h => q18) (Tropic.fork q12 7 (fun h => q19) fun h => q20))) }
   have q22 := Tropic.spot_intro q12 q21 4 (Tropic.Step.cost q12 q13) 7 rfl rfl
   let q23 := Tropic.Mag.join q12 (Tropic.Mag.join q12 (Ej 0) q13) (Scale.v payScale)
   have q24 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q12 q23)
   have q25 := Tropic.Mag.marked _ _ _ _ _ q22 (Tropic.Mag.rightMark _ _ _ _ q24)
   let q26 := Tropic.Step.two q12
   have q27 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q12 q21 3 q13 7 rfl rfl) _ _ q22 (Tropic.Step.cost_lb q12 q13) (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Mag.twoMark q12 q23)
   have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ _ _ (@Tropic.Mag.ofOne q12 _ _ (@Tropic.spot_intro q12 _ 1 q14 7 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q25 _ q27)
   have q29 := Tropic.checked q12 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))))) 7 rfl rfl
   have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q21 1 q14 7 rfl rfl) _ _ (Tropic.spot_intro q12 q21 3 q13 7 rfl rfl) q15 q16 _ q28 q29
   have q31 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 14 rfl)
   have q32 := @Iff.mp _ (¬Tropic.Cmp q12 q13 (Ej 14) q14) (@Iff.refl _) q31
   have q33 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q21 5 (Ej 14) 7 rfl rfl) _ _ (Tropic.spot_intro q12 q21 1 q14 7 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q32) (@Tropic.Mag.rightMark q12 q23 _ _
     (Tropic.Mag.rootMark q12 q23))
   have q34 := Tropic.checked q12 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 5))))) 7 rfl rfl
   have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q21 1 q14 7 rfl rfl) _ _ (Tropic.spot_intro q12 q21 5 (Ej 14) 7 rfl rfl) q32 q16 _ q33 q34
   let q37 := Tropic.Step.zero q12
   have q39 := fun (q36 : Tropic.Good q12 false false q19) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) (Scale.R.val (dim p.V))) (¬Tropic.Good q12 true true q19) (Tropic.Op.ltNot q12 q37 q19) (@Iff.mp _ _
     (@RTrop.lt _ _ _) (@And.left _ _ (@tape_size z qi1 m p))) (Tropic.Step.of_zero q12 q19 true q36)
   have q40 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q21 1 q14 7 rfl rfl)
   have q41 := Tropic.Mag.ofUnit _ _ q23 _ (Tropic.Mag.negUnit _ _ _ q40)
   have q42 := Tropic.spot_intro q12 q21 2 (Scale.v compileScale) 7 rfl rfl
   have q44 := Tropic.Mag.ofUnit _ _ (Ej 0) _ (Tropic.Mag.negUnit _ _ _ q40)
   have q47 := fun (q45 : Tropic.Good q12 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q45)
   have q52 := fun (q43 : Tropic.Cmp q12 q26 q17 q14) => have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q21 0 q17 7 rfl rfl) _ _ (Tropic.spot_intro q12 q21 1 q14 7 rfl rfl) q43 q47 (Tropic.Mag.twoMark q12 (Ej 0)) :);
     have q49 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q21 0 q17 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q44 _ q48) (@Tropic.checked q12 q21 _ 7 rfl rfl) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q21 3 q13 7 rfl rfl) _ _ (Tropic.spot_intro q12 q21 1 q14 7 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q15) q49 :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q21 1 q14 7 rfl rfl) _ _ (Tropic.spot_intro q12 q21 3 q13 7 rfl rfl) q15 q16 _ q50 (@Tropic.checked q12 q21 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q51 :)
   have q53 := Tropic.Mag.weak q12 q21 q23 q26 q17 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro q12 q21 0 q17 7 rfl rfl) (Scale.v compileScale) (Tropic.Pack.spot (Nat.pow 7 2)) q42 (Tropic.Step.cost_ub _ _ q52) q47
     (Tropic.Mag.twoMark q12 q23)
   have q54 := Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.cost_ub _ _ q52) q47
   have q55 := Tropic.Mag.weak _ _ _ _ _ _ q42 _ _ (Tropic.spot_intro q12 q21 1 q14 7 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q54 (Tropic.Mag.rightMark _ _ _ _ q24)
   have q56 := Tropic.Mag.plus _ _ _ _ q41 _ (Tropic.Mag.plus _ _ _ _ q53 _ q55)
   have q57 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q21 0 q17 7 rfl rfl) _ q56 (@Tropic.checked q12 q21 _ 7 rfl rfl)
   have q58 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q21 7 q19 7 rfl rfl) _ _ (Tropic.spot_intro q12 q21 1 q14 7 rfl rfl) (@And.left _ _ (@And.right _ _ (@tape_size z qi1 m p))) q39 q57
   let q60 := Scale.R.val (B d (base p) q3)
   let q61 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q60 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
   let q62 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q61
   have q63 := @Iff.mp _ (Tropic.Good q12 true true q60) (@RTrop.le z.G (B d (base p) q3) 0) (@B_nonpos _ qi1 m p d (base p) q3)
   have q64 := Tropic.X.D.good q12 true q18 true q60 q62 (Tropic.X.NF.atom q12 q60) q63
   have q65 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q69 := fun (q67 : Tropic.Good q12 false false q18) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q9) (¬Tropic.Good q12 true true q18) (Tropic.Op.ltNot q12 q37 q18) (@Iff.mp _ _ (@RTrop.lt _ _ _) pos)
     (Tropic.Step.of_zero q12 q18 true q67)
   let q75 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
   let q76 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q75
   let q78 := Scale.R.val (Sub.dim b.s.lo)
   let q79 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q78 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
   have q80 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q12) q79
   have q81 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q80 rfl
   let q82 := Scale.R.val b.tilt
   have q83 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q82 _ _ _ 1 q80
   have q84 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q83 rfl
   let q85 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q79
   let q86 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q82 (nat_lit 1) q79
   let q87 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q86
   have q88 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q12) q85 q87
   have q89 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q81 q84 q88
   let q90 := Scale.R.val q4 * q78
   let q91 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q82 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
   have q92 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q91 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q93 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12)))
   have q94 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q92 q93
   let q95 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) q82
   have q96 := Tropic.X.NF.sub _ q14 _ q95 _ _ _ (Tropic.Op.subRow q12 q14 q82) (Tropic.X.NF.one q12) (Tropic.X.NF.atom q12 q82) q94
   let q97 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q91)
   let q98 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q87 q85
   have q99 := Tropic.X.NF.mul q12 q95 q78 q90 q97 q85 q98 (@Eq.refl (Hy ℝ) q90) q96 (Tropic.X.NF.atom q12 q78) q89
   have q100 := Iff.mp (@RTrop.le z.G b.tilt 1) (And.right (@tint _ qi1 m p d b))
   have q101 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ q82 (@Scale.R.val z.G 1)) (Tropic.Good q12 true true (Tropic.Op.sub q12 q82 q14)) (Tropic.Op.leSub q12 q82 q14) q100
   have q102 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q103 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q91)
   have q104 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q102 q103
   have q105 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q82 q14) (Tropic.X.NF.atom q12 q82) (Tropic.X.NF.one q12) q104
   have q106 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q91 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q107 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q12))
   have q108 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q102 q106 q107
   have q109 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q95 _ _ _ q105 q101) q108
   have q110 := Tropic.Step.prod_sign q12 q95 q78 q90 rfl false false (Tropic.X.D.donePos _ _ _ _ q109 q96) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Sub.dim_nonneg _ _ _ _ _))
   have q111 := Tropic.X.D.good q12 true q18 false q90 q98 q99 q110
   have q112 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q12) q76 q85
   let q113 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q85 q76
   have q114 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q87 q113
   have q115 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q112 q114
   let q116 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q61
   have q117 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q12) q116 q87
   let q118 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q87 q116
   have q119 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q118 q113
   have q120 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q117 q119
   let q122 := Scale.R.val (Sub.dim q3)
   let q123 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
   have q124 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q123 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q125 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q122 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q12))
   let q126 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q125
   have q127 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q12) q126
   have q128 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q124 q127
   have q129 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q12 q122 q19) (Tropic.X.NF.atom q12 q122) (Tropic.X.NF.atom q12 q19) q128
   have q130 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 q122 q19)) (Tropic.Op.leSub q12 q122 q19) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Sub.dim_le _ _ _ _ q3))
   have q131 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q125 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q132 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q131 q124 q107
   have q133 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q18 _ _ _ q129 q130) q132
   let q134 := Tropic.Op.mul q12 q82 q122
   have q135 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q12) q125
   have q136 := @Cash.Proof.preL _ (Tropic.X.NF.setup q12) q82 _ _ _ 1 q135
   have q137 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q136 rfl
   let q138 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q12) q82 (nat_lit 1) q125
   let q139 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q138
   have q140 := Tropic.X.NF.mul q12 q82 q122 q134 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q91) q126 q139 (@Eq.refl (Hy ℝ) q134) (Tropic.X.NF.atom q12 q82) (Tropic.X.NF.atom q12 q122) q137
   have q141 := @Iff.mp _ (Tropic.Good q12 true false q82) (@RTrop.le z.G 0 b.tilt) (And.left (@tint _ qi1 m p d b))
   have q142 := @Sub.dim_nonneg z.G (Input.sig z) m.C ((base p).X) q3
   have q143 := @Iff.mp _ (Tropic.Good q12 true false q122) (@RTrop.le z.G 0 (Sub.dim q3)) q142
   have q144 := Tropic.Step.prod_sign _ _ _ q134 (@Eq.refl (Hy ℝ) q134) _ _ q141 q143
   have q145 := Tropic.X.D.good q12 true q18 false q134 q139 q140 q144
   let q146 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q123
   have q147 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q12) q146 q139
   let q148 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q125
   have q149 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q148 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q139 q146)
   have q150 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q147 q149
   have q152 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q123 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q154 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q148 q139
   have q155 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q12) q139
   have q156 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q12) q139 q146 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q123) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q12)) q139 q124 q155
   have q157 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q156 q154
   have q159 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q118 q148
   have q160 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q12) q85 q139
   let q161 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q139 q85
   have q162 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q161 q76
   have q163 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q160 q162
   have q164 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q118 q148) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q161 q76)
   have q165 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q159 q163 q164
   let q166 := q60 + Scale.R.val q5
   let q167 := Scale.R.val q4 * q122
   have q168 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q135 rfl
   have q169 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q12) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q136 rfl
   let q170 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q138
   have q171 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q126 q170
   have q172 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ q168 q169 q171
   let q173 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q126 q170
   have q174 := Tropic.X.NF.mul q12 q95 q122 q167 q97 q126 q173 (@Eq.refl (Hy ℝ) q167) q96 (Tropic.X.NF.atom q12 q122) q172
   have q175 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q62 q126
   let q176 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q62 q126
   have q177 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q12) q176 q170
   have q178 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q175 q177
   let q179 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q12) q176 q170
   have q180 := Tropic.X.NF.add q12 q60 q167 q166 q62 q173 q179 (@Eq.refl (Hy ℝ) q166) (Tropic.X.NF.atom q12 q60) q174 q178
   have q181 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q182 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q12) q62
   have q183 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q181 q182
   have q184 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q183 q175
   have q185 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q186 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q12) q170
   have q187 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q188 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q12) _ _ _ _ _ q187 q186
   have q189 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q188 q185 q186
   have q190 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q184 q189 q177
   have q191 := Tropic.X.NF.sub _ q166 (q20 + Scale.R.val q7) q18 _ _ _ (@Tropic.Op.subRow q12 _ _) q180 (@Tropic.X.NF.add q12 q20 q90 _ q76 q98 _ rfl (Tropic.X.NF.atom q12 q20) q99 q115) q190
   have q192 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q125 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q193 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q194 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q195 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q12) q87 q116 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨1, 0, 0⟩) q86) q62 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q12)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q12))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q12)) q193 q194 q107
   have q196 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q195 q192 q107
   have q197 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q198 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q138 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q199 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q12) q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q200 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q198 q199 q107
   have q201 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q200 q197 q107
   have q202 := @Cash.Proof.both _ (Tropic.X.NF.setup q12) _ _ _ _ _ _ _ q196 q201 q107
   have q209 := fun (q1 : ¬Scale.Mod payScale q9) => have q74 := (fun (q66 : Tropic.Cmp q12 q26 q18 q20) => have q70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q21 8 q20 7 rfl rfl) _ _
     (Tropic.spot_intro q12 q21 1 q14 7 rfl rfl) k (Tropic.Step.cmp_link _ _ _ _ q66 q69) (@Tropic.Mag.rightMark q12 q23 _ _ (Tropic.Mag.rootMark q12 q23)) :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q21 6 q18 7 rfl rfl) _ _ (Tropic.spot_intro q12 q21 8 q20 7 rfl rfl) q66 q69 (Tropic.Mag.twoMark q12 q23) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q21 1 q14 7 rfl rfl) _ _
     (Tropic.spot_intro q12 q21 6 q18 7 rfl rfl) q1 q16 _ (Tropic.Mag.plus _ _ _ _ q70 _ q71) (@Tropic.checked q12 q21 _ 7 rfl rfl) :); have q73 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q30 q35) q72 :);
     (Tropic.Mag.finish _ _ q73 :) :); have q77 := (Tropic.X.D.small q12 true q18 false q20 q76 (Tropic.X.NF.atom q12 q20) q74 :); have q121 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q64 q65)
     (Tropic.X.D.plus _ _ _ _ _ _ q77 q111 q115) q120 :); have q205 := (fun (q59 : ¬Tropic.Cmp q12 q26 q18 q19) => have q151 := (Tropic.X.D.small q12 true q18 true q19 q146 (Tropic.X.NF.atom q12 q19) q59 :);
     have q153 := (Tropic.X.D.negate q12 true q18 q146 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q12) (⟨0, 1, 0⟩) q123) q151 q152 :); have q158 := (Tropic.X.D.plus _ _ _ _ _ _ q153 (Tropic.X.D.plus _ _ _ _ _ _ q133 q145 q150) q157 :);
     have q203 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q121 q158 q165) q191 q202 :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q9) (¬Tropic.Good q12 true true q18) (Tropic.Op.ltNot q12 q37 q18)
     (@Iff.mp _ _ (@RTrop.lt _ _ _) pos) q203 :) :); have q206 := (Tropic.Mag.weak q12 q21 q23 q26 q18 (Tropic.Pack.spot (Nat.pow 7 6)) (Tropic.spot_intro q12 q21 6 q18 7 rfl rfl) q19 (Tropic.Pack.spot (Nat.pow 7 7))
     (Tropic.spot_intro q12 q21 7 q19 7 rfl rfl) (Classical.byContradiction q205) q69 (Tropic.Mag.twoMark q12 q23) :); have q207 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q21 1 q14 7 rfl rfl) _ _
     (Tropic.spot_intro q12 q21 6 q18 7 rfl rfl) q1 q16 _ (Tropic.Mag.plus _ _ _ _ q58 _ q206) (@Tropic.checked q12 q21 _ 7 rfl rfl) :); have q208 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q30 q35) q207 :);
     (Tropic.Mag.finish _ _ q208 :)
   exact Classical.byContradiction q209)

theorem step_pos : 0 < b.step := b.step_size.1

end Band
namespace Band
variable {d} (b : d.Band)

/-- Potential deficit from powered north, in step units. -/
def slack (x : (p.V.pow I).Sector) :=
  (d.pot b.tilt (p.deck I) (b.n.pow I) - d.pot b.tilt (p.deck I) x) / b.step

/-- Normalized left gain from powered south. -/
def level (x : (p.V.pow I).Sector) :=
  (d.left b.tilt (p.deck I) x.lo - d.left b.tilt (p.deck I) (b.s.pow I).lo) / b.step

/-- Normalized right gain from powered south. -/
def rival (x : (p.V.pow I).Sector) :=
  (d.right b.tilt (p.deck I) x.hi - d.right b.tilt (p.deck I) (b.s.pow I).hi) / b.step

theorem legal_slack :
    Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] => b.slack (I := I)) := by unfold slack; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Scale.legal_div_const (step b) J_2) (Plot.app
      (Plot.app (Scale.legal_sub J_2) (Plot.app (Plot.app (Plot.app (Plot.app (legal_pot J_2) (legal_auto d J_2)) (legal_auto b.tilt J_2)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
      (Seat.legal_mk p J_2) (Plot.app (Plot.app (Plot.app (legal_pow J_2) (legal_auto (base p).X J_2)) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
      (plot_proof fun i => x_1 (ieval r_1 i)))) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pow J_3) (legal_auto (base p).X J_3)) (legal_auto (base p).X J_3)) (Plot.app (Plot.app
      (Seat.legal_guardMap p J_3) (legal_auto (base p) J_3)) ‹Plot x_3›)) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
      (plot_id J_3)))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 i))))) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (legal_pow J_3) (Plot.app (Plot.app (Seat.legal_src p J_3) (legal_auto (base p) J_3)) ‹Plot x_3›))
      (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 i))))) (plot_fun
      fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_tubePow J_3) (legal_auto (base p).X J_3)) (Plot.app (Plot.app (Seat.legal_src p J_3) (legal_auto (base p) J_3)) ‹Plot x_3›))
      (legal_auto p.K J_3)) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun i =>
      Seat.instLawLawTargetSigmaObjCProdForallElGuardsHomForallTestsForallPowK._proof_1 p)) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 i)))) (Plot.app (Plot.app (Seat.legal_tube p J_3) (legal_auto (base p) J_3)) ‹Plot x_3›)))
      (plot_proof fun i => Seat.pow._proof_5 (base p) (x (ieval r (ieval r_1 i))))) (plot_proof fun i => Seat.pow._proof_6 (base p) (x (ieval r (ieval r_1 i))))) (plot_proof fun i => Seat.pow._proof_7 (base p) (x (ieval r (ieval r_1 i)))))
      (plot_proof fun i => Seat.pow._proof_2 (base p) (x (ieval r (ieval r_1 i))))) (plot_proof fun i => Seat.pow._proof_3 (base p) (x (ieval r (ieval r_1 i))))) (plot_proof fun i => Seat.pow._proof_4 (base p) (x (ieval r (ieval r_1 i))))))
      (Plot.app (Plot.app (Plot.app (Plot.app (Sector.legal_pow J_2) (legal_auto p.V J_2)) (legal_auto b.n J_2)) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
      (plot_id J_2))))) (plot_proof fun i => x_1
      (ieval r_1 i))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_pot J_2) (legal_auto d J_2)) (legal_auto b.tilt J_2)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Seat.legal_mk p J_2) (Plot.app (Plot.app (Plot.app (legal_pow J_2) (legal_auto (base p).X J_2)) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (plot_proof fun i => x_1 (ieval r_1 i)))) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pow J_3) (legal_auto (base p).X J_3)) (legal_auto (base p).X J_3)) (Plot.app (Plot.app (Seat.legal_guardMap p J_3) (legal_auto (base p) J_3)) ‹Plot x_3›)) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 i))))) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (legal_pow J_3) (Plot.app (Plot.app (Seat.legal_src p J_3) (legal_auto (base p) J_3)) ‹Plot x_3›)) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 i))))) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_tubePow J_3) (legal_auto (base p).X J_3)) (Plot.app (Plot.app (Seat.legal_src p J_3) (legal_auto (base p) J_3)) ‹Plot x_3›)) (legal_auto p.K J_3)) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun i => Seat.instLawLawTargetSigmaObjCProdForallElGuardsHomForallTestsForallPowK._proof_1 p)) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 i)))) (Plot.app (Plot.app (Seat.legal_tube p J_3) (legal_auto (base p) J_3)) ‹Plot x_3›))) (plot_proof fun i => Seat.pow._proof_5 (base p) (x (ieval r (ieval r_1 i))))) (plot_proof fun i => Seat.pow._proof_6 (base p) (x (ieval r (ieval r_1 i))))) (plot_proof fun i => Seat.pow._proof_7 (base p) (x (ieval r (ieval r_1 i))))) (plot_proof fun i => Seat.pow._proof_2 (base p) (x (ieval r (ieval r_1 i))))) (plot_proof fun i => Seat.pow._proof_3 (base p) (x (ieval r (ieval r_1 i))))) (plot_proof fun i => Seat.pow._proof_4 (base p) (x (ieval r (ieval r_1 i)))))) ‹Plot x_2›))

theorem legal_level :
    Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] => b.level (I := I)) := by unfold level; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Scale.legal_div_const (step b) J_2) (Plot.app
      (Plot.app (Scale.legal_sub J_2) (Plot.app (Plot.app (Plot.app (Plot.app (legal_left J_2) (legal_auto d J_2)) (legal_auto b.tilt J_2)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
      (Seat.legal_mk p J_2) (Plot.app (Plot.app (Plot.app (legal_pow J_2) (legal_auto (base p).X J_2)) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
      (plot_proof fun i => x_1 (ieval r_1 i)))) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pow J_3) (legal_auto (base p).X J_3)) (legal_auto (base p).X J_3)) (Plot.app (Plot.app
      (Seat.legal_guardMap p J_3) (legal_auto (base p) J_3)) ‹Plot x_3›)) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
      (plot_id J_3)))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 i))))) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (legal_pow J_3) (Plot.app (Plot.app (Seat.legal_src p J_3) (legal_auto (base p) J_3)) ‹Plot x_3›))
      (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 i))))) (plot_fun
      fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_tubePow J_3) (legal_auto (base p).X J_3)) (Plot.app (Plot.app (Seat.legal_src p J_3) (legal_auto (base p) J_3)) ‹Plot x_3›))
      (legal_auto p.K J_3)) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun i =>
      Seat.instLawLawTargetSigmaObjCProdForallElGuardsHomForallTestsForallPowK._proof_1 p)) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 i)))) (Plot.app (Plot.app (Seat.legal_tube p J_3) (legal_auto (base p) J_3)) ‹Plot x_3›)))
      (plot_proof fun i => Seat.pow._proof_5 (base p) (x (ieval r (ieval r_1 i))))) (plot_proof fun i => Seat.pow._proof_6 (base p) (x (ieval r (ieval r_1 i))))) (plot_proof fun i => Seat.pow._proof_7 (base p) (x (ieval r (ieval r_1 i)))))
      (plot_proof fun i => Seat.pow._proof_2 (base p) (x (ieval r (ieval r_1 i))))) (plot_proof fun i => Seat.pow._proof_3 (base p) (x (ieval r (ieval r_1 i))))) (plot_proof fun i => Seat.pow._proof_4 (base p) (x (ieval r (ieval r_1 i))))))
      (Plot.app (Plot.app (Sector.legal_lo J_2) (Plot.app (Plot.app (Plot.app (legal_pow J_2) (legal_auto p.V J_2)) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
      (plot_id J_2))))) (plot_proof fun i => x_1
      (ieval r_1 i)))) ‹Plot x_2›))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_left J_2) (legal_auto d J_2)) (legal_auto b.tilt J_2)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Seat.legal_mk p J_2) (Plot.app (Plot.app (Plot.app (legal_pow J_2) (legal_auto (base p).X J_2)) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (plot_proof fun i => x_1 (ieval r_1 i)))) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pow J_3) (legal_auto (base p).X J_3)) (legal_auto (base p).X J_3)) (Plot.app (Plot.app (Seat.legal_guardMap p J_3) (legal_auto (base p) J_3)) ‹Plot x_3›)) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 i))))) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (legal_pow J_3) (Plot.app (Plot.app (Seat.legal_src p J_3) (legal_auto (base p) J_3)) ‹Plot x_3›)) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 i))))) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_tubePow J_3) (legal_auto (base p).X J_3)) (Plot.app (Plot.app (Seat.legal_src p J_3) (legal_auto (base p) J_3)) ‹Plot x_3›)) (legal_auto p.K J_3)) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun i => Seat.instLawLawTargetSigmaObjCProdForallElGuardsHomForallTestsForallPowK._proof_1 p)) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 i)))) (Plot.app (Plot.app (Seat.legal_tube p J_3) (legal_auto (base p) J_3)) ‹Plot x_3›))) (plot_proof fun i => Seat.pow._proof_5 (base p) (x (ieval r (ieval r_1 i))))) (plot_proof fun i => Seat.pow._proof_6 (base p) (x (ieval r (ieval r_1 i))))) (plot_proof fun i => Seat.pow._proof_7 (base p) (x (ieval r (ieval r_1 i))))) (plot_proof fun i => Seat.pow._proof_2 (base p) (x (ieval r (ieval r_1 i))))) (plot_proof fun i => Seat.pow._proof_3 (base p) (x (ieval r (ieval r_1 i))))) (plot_proof fun i => Seat.pow._proof_4 (base p) (x (ieval r (ieval r_1 i)))))) (Plot.app (Plot.app (Sector.legal_lo J_2) (Plot.app (Plot.app (Plot.app (legal_pow J_2) (legal_auto p.V J_2)) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (plot_proof fun i => x_1 (ieval r_1 i)))) (Plot.app (Plot.app (Plot.app (Plot.app (Sector.legal_pow J_2) (legal_auto p.V J_2)) (legal_auto b.s J_2)) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
      (plot_id J_2))))) (plot_proof fun i => x_1 (ieval r_1 i))))))

/-- At powered-north potential through compilation scale on this unit
(maximal in that sense for small enough powers). -/
def Crisp (x : (p.V.pow I).Sector) := compileScale.Tiny (b.slack x).val

/-- Crisp and in band. -/
def Tight (x : (p.V.pow I).Sector) :=
  b.s.pow I ≤ x ∧ x ≤ b.n.pow I ∧ b.Crisp x

theorem conservation (x : (p.V.pow I).Sector) :
    b.slack x = b.slack (b.s.pow I) - (b.level x + b.rival x) := by
  unfold slack pot level rival; ring

@[simp] theorem slack_n : b.slack (b.n.pow I) = 0 := by simp [slack]

@[simp] theorem level_s : b.level (b.s.pow I) = 0 := by simp [level]

@[simp] theorem level_n : b.level (b.n.pow I) = z.G.res (hcard I) := by
  rw [level,Sector.lo_pow,Sector.lo_pow,
    (d.score_left _).pow,(d.score_left _).pow,← mul_sub]
  exact mul_div_cancel_right₀ _ b.step_pos.ne'

theorem submod (x y : (p.V.pow I).Sector) :
    b.slack (x ⊓ y) + b.slack (x ⊔ y) ≤ b.slack x + b.slack y := by
  unfold slack
  rw [← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ b.step_pos.le
  rw [sub_add_sub_comm, sub_add_sub_comm]
  exact sub_le_sub le_rfl (d.pot_supermod ..)

theorem tight_n : b.Tight (b.n.pow I) :=
  ⟨Sector.pow_mono b.le,le_rfl,by rw [Crisp,slack_n]; (set_option backward.isDefEq.respectTransparency false in
                                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                       let q5 := Tropic.Step.one q4
                                                       let q6 := Tropic.Step.zero q4
                                                       have q7 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
                                                       have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 5) q5) (@Iff.refl _) q7
                                                       have q9 := Tropic.Step.cmp_link q4 (Scale.v compileScale) (Ej 5) q5 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                       have q10 := Tropic.Op.subRow q4 (Scale.v compileScale) (Scale.v compileScale)
                                                       have q11 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4)
                                                         (Scale.v compileScale) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                       have q12 := Tropic.X.NF.sub _ _ _ _ _ _ _ q10 (Tropic.X.NF.atom q4 (Scale.v compileScale)) (Tropic.X.NF.atom q4 (Scale.v compileScale)) q11
                                                       have q13 := Tropic.Op.eqSub q4 (Scale.v compileScale) (Scale.v compileScale)
                                                       have q14 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Scale.v compileScale) (Scale.v compileScale))) q13 rfl
                                                       have q15 := Tropic.X.D.good _ _ q6 _ _ _ q12 (Tropic.Step.of_zero _ _ false q14)
                                                       have q16 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0) (nat_lit 1)
                                                         (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                       have q17 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) (Ej 0)) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 (Ej 0)) q16
                                                       have q18 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) (Ej 0))) (Tropic.Op.leSub q4 (Ej 0) (Ej 0)) (@And.left _ _ (@Ej_trigger _))
                                                       have q19 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                                                       have q20 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q17 q18) q19
                                                       have q21 := Tropic.X.D.doneNeg _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) q20 rfl q19
                                                       have q22 := Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q15 rfl) q21
                                                       have q23 := fun (q2 : Tropic.Cmp q4 (Scale.v compileScale) q5 q6) => Tropic.Step.cmp_link _ _ _ _ q2 q9 q22
                                                       have q24 := Iff.refl (@Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _ (Scale.v compileScale) 1 (@Scale.R.val z.G 0)))
                                                       have q25 := @Iff.mpr _ (¬Tropic.Cmp q4 (Scale.v compileScale) q5 q6) q24 q23
                                                       have q26 := fun (q1 : @Not (@Scale.Tiny compileScale (@Scale.R.val z.G 0))) => q1 q25
                                                       exact Classical.byContradiction q26)⟩

variable [compileScale.Small I]

theorem peak_n : d.Peak b.tilt (p.deck I) (b.n.pow I) := by
  have : feeScale.Small I :=
    (inferInstance : compileScale.Small I).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                     have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 5) (Tropic.Step.one q4)) (@Iff.refl _) q2
                                                     have q6 := Tropic.Step.cmp_link q4 (Scale.v compileScale) (Ej 5) (Tropic.Step.one q4) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q5)
                                                     have q7 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v compileScale) fun h => Ej 10) }) 0
                                                       (Tropic.Step.one q4) 5 rfl rfl
                                                     have q8 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v compileScale) fun h => Ej 10) }) 1
                                                       (Scale.v compileScale) 5 rfl rfl
                                                     have q10 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v feeScale) (Ej 5))
                                                     have q12 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v compileScale) fun h => Ej 10) }) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                     have q14 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 10 rfl)
                                                     have q15 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 5) (Ej 10) (Tropic.Step.one q4)) (@Iff.refl _) q14
                                                     have q16 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 5 rfl rfl) _ _ q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q15) (@Tropic.Mag.leftMark q4 _ _ _ q10)
                                                     have q17 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v compileScale) fun h => Ej 10) }) 2
                                                       (Ej 10) 5 rfl rfl
                                                     have q18 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v compileScale) fun h => Ej 10) }) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 5 2))))) 5 rfl rfl
                                                     have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q17 q15 q6 _ q16 q18
                                                     have q21 := fun (q1 : ¬compileScale ≤ feeScale) => have q9 := (Tropic.Step.cmp_z q4 (Scale.v feeScale) (Scale.v compileScale) (Tropic.Step.one q4) q1 :);
                                                       have q11 := (Tropic.Mag.weak _ _ _ _ _ _ q8 _ _ q7 (And.left (EjS_cmp 5)) q9 (Tropic.Mag.rightMark _ _ _ _ q10) :);
                                                       have q13 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q8 q1 q6 _ q11 q12 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q13 q19) :)
                                                     exact Classical.byContradiction q21))
  exact b.peak.pow

set_option maxHeartbeats 4000000 in
theorem nn (x : (p.V.pow I).Sector) :
    0 ≤ₐ[compileScale.v] (b.slack x).val := by
  unfold slack
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := Scale.v compileScale
   have q3 := Input.instLightGMarks z
   let q4 := pot d b.tilt (deck p I) (Sector.pow b.n I)
   let q5 := q4 - pot d b.tilt (deck p I) x
   let q6 := Scale.R.val (q5 / step b)
   have q7 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 10) 14 rfl)
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.one q9
   have q11 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 10) (Ej 14) q10) (@Iff.refl _) q7
   have q12 := Tropic.Step.cmp_link q9 (Scale.v payScale) (Ej 14) q10 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q11)
   let q13 := Ej 5
   let q14 := Ej 6
   let q15 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Ej 0) q13) q14) (Scale.v feeScale)
   have q16 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q9 q15)
   have q17 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q16)
   let q18 := Tropic.Step.cost q9 q2
   let q19 := Scale.v (EjS 6)
   let q20 := Tropic.Step.cost q9 q19
   let q21 := Tropic.Step.cost q9 q14
   let q22 := Scale.R.val (pot d b.tilt (deck p I) x)
   let q23 := Scale.R.val q4
   let q24 := q22 - q23
   let q25 := max q24 0
   let q26 := 0 - q6
   let q27 := max q26 0
   let q28 := Scale.R.val (step b)
   let q29 := Tropic.Op.mul q9 q28 q27
   let q30 : (Tropic.Basis q9) := { base := 13, env := Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q18) (Tropic.fork q9 1 (fun h => q10) fun h => q2)) (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => q20) fun h => q19)
                                      (Tropic.fork q9 5 (fun h => q13) fun h => Tropic.Step.cost q9 q13))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => q14) (Tropic.fork q9 8 (fun h => q21) fun h => Ej 10)) (Tropic.fork q9 11
     (Tropic.fork q9 10 (fun h => q25) fun h => q27) (Tropic.fork q9 12 (fun h => q28) fun h => q29))) }
   have q31 := Tropic.spot_intro q9 q30 6 (Tropic.Step.cost q9 q13) 13 rfl rfl
   have q32 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q33 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 0) q13 q10) (@Iff.refl _) q32
   let q34 := Tropic.Step.two q9
   have q35 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q9 q30 5 q13 13 rfl rfl) _ _ q31 (Tropic.Step.cost_lb q9 q13) (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Mag.twoMark q9 q15)
   have q36 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q31 q17) _ q35
   have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ (@Tropic.spot_intro q9 _ 1 q10 13 rfl rfl))) _ q36
   have q38 := Tropic.checked q9 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))))) 13 rfl rfl
   have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q30 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q9 q30 5 q13 13 rfl rfl) q33 q12 _ q37 q38
   have q40 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q30 1 q10 13 rfl rfl)
   have q41 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q9 q30 8 q21 13 rfl rfl) (@Tropic.Mag.rightMark q9 q15 _ q14 q16)
   have q42 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 6 rfl)
   have q43 := @Iff.mp _ (¬Tropic.Cmp q9 q13 q14 q10) (@Iff.refl _) q42
   have q44 := Tropic.Mag.weak q9 q30 q15 q34 q14 (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.spot_intro q9 q30 7 q14 13 rfl rfl) q21 (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.spot_intro q9 q30 8 q21 13 rfl rfl) (Tropic.Step.cost_lb q9 q14)
     (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.twoMark q9 q15)
   have q45 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q40) _ (Tropic.Mag.plus _ _ _ _ q41 _ q44)
   have q46 := Tropic.checked q9 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))))) 13 rfl rfl
   have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q30 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q9 q30 7 q14 13 rfl rfl) q43 q12 _ q45 q46
   have q48 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 10 rfl)
   have q49 := @Iff.mp _ (¬Tropic.Cmp q9 q14 (Ej 10) q10) (@Iff.refl _) q48
   have q50 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q30 9 (Ej 10) 13 rfl rfl) _ _ (Tropic.spot_intro q9 q30 1 q10 13 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q49) (@Tropic.Mag.rightMark q9 q15 _ _
     (Tropic.Mag.rootMark q9 q15))
   have q51 := Tropic.checked q9 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 9))))) 13 rfl rfl
   have q52 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q30 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q9 q30 9 (Ej 10) 13 rfl rfl) q49 q12 _ q50 q51
   have q53 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q47) q52
   have q54 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v feeScale) q10 q25) (@Iff.refl _) (@peak_n _ qi1 m p _ qi2 d b qi3 x)
   let q57 := Tropic.Step.zero q9
   have q58 := Iff.mp (@RTrop.lt z.G 0 (step b)) (@And.left _ _ (@step_size z qi1 m p d b))
   let q59 := Tropic.Op.inv q9 q28
   have q63 := fun (q56 : Tropic.Good q9 false false q28) => have q60 := (Iff.mpr (Tropic.Step.inv_good q9 q28 q59 rfl false false) q56 :); have q61 := (Iff.mp (Tropic.Step.inv_good q9 q28 q59 rfl true true)
     (Tropic.Step.of_zero _ _ true q60) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q28) (¬Tropic.Good q9 true true q28) (Tropic.Op.ltNot q9 q57 q28) q58 q61 :)
   have q69 := fun (q67 : ¬Tropic.Good q9 true false q59) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q28) (¬Tropic.Good q9 true true q28) (Tropic.Op.ltNot q9 q57 q28) q58 (@Iff.mp _ _
     (Tropic.Step.inv_good q9 q28 q59 rfl true true) (@Tropic.Step.sign_cover q9 q59 q67))
   have q70 := Iff.mp (Tropic.Step.inv_good q9 q28 q59 rfl true false) (Classical.byContradiction q69)
   let q73 := Tropic.Op.sub q9 q27 q57
   let q74 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   let q75 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q74
   have q76 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q75
   have q77 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) _ (Tropic.Op.subRow q9 q27 q57) (Tropic.X.NF.atom q9 q27) (@Eq.refl (Hy ℝ) q57) q76
   have q81 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q83 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q89 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   have q90 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q91 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   let q92 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q91
   have q93 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q92
   have q94 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q90 q93
   have q95 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q22 q23) (Tropic.X.NF.atom q9 q22) (Tropic.X.NF.atom q9 q23) q94
   have q96 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q97 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q91 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q98 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   let q99 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q98
   have q100 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q99
   have q101 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q97 q100
   have q102 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q99
   have q103 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q96 q101 q102
   have q104 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q25 q24) (Tropic.X.NF.atom q9 q25) q95 q103
   have q105 := Tropic.X.D.good _ true q29 false _ _ q104 (Tropic.Op.maxX q9 q24 q57)
   have q107 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q109 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q110 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q91
   have q111 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q110
   have q112 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q109 q111
   let q113 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q89
   have q114 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q113 q110
   have q115 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q112 q114
   let q116 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q59 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   have q117 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q116
   have q118 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q23 _ _ _ 1 q117
   have q119 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q118 (@Eq.refl Bool true)
   have q120 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q22 _ _ _ 1 q117
   have q121 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q120 rfl
   let q122 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q23 (nat_lit 1) q116
   let q123 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q122
   let q124 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q22 (nat_lit 1) q116
   let q125 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q124
   have q126 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q123 q125
   have q127 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q119 q121 q126
   let q128 := q23 - q22
   have q129 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q113
   have q130 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q9) q113 q110 q92 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q113 q97 q129
   let q131 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q113 q110
   have q132 := Tropic.X.NF.sub q9 q23 q22 q128 q113 q92 q131 (Tropic.Op.subRow q9 q23 q22) (Tropic.X.NF.atom q9 q23) (Tropic.X.NF.atom q9 q22) q130
   let q133 := Scale.R.val q5 / q28
   have q134 := Tropic.X.NF.mul _ q128 _ q133 _ _ _ (Tropic.Op.divRow q9 q128 q28) q132 (Tropic.X.NF.atom q9 q59) q127
   have q135 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q124 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q136 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q122 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q137 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9))
   have q138 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q135 q136 q137
   have q139 := Tropic.X.NF.sub q9 q57 q133 q26 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q125 q123) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q124) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q122)) (Tropic.Op.subRow q9 q57 q133) (@Eq.refl (Hy ℝ) q57) q134 q138
   have q140 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q124 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q141 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q75
   have q142 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q122 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q143 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q142 q76
   have q144 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q140 q143 q141
   have q145 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q27 q26) (Tropic.X.NF.atom q9 q27) q139 q144
   have q146 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q74
   have q147 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q28 _ _ _ 1 q146
   have q148 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q147 rfl
   have q149 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q28 _ _ _ 1 q117
   have q150 := @Cash.Proof.preR _ (Tropic.X.NF.setup q9) q23 _ _ _ 1 q149
   have q151 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q150 (@Eq.refl Bool true)
   let q152 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q28 (nat_lit 1) q74
   let q153 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q152
   let q154 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q28 (nat_lit 1) q116
   let q155 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q23 (nat_lit 1) q154
   let q156 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q155
   have q157 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q153 q156
   have q158 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q148 q151 q157
   have q159 := @Cash.Proof.preR _ (Tropic.X.NF.setup q9) q22 _ _ _ 1 q149
   have q160 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q159 (@Eq.refl Bool true)
   let q161 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q22 (nat_lit 1) q154
   let q162 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q161
   have q163 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q162 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q156 q153)
   have q164 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q160 q158 q163
   let q165 := Tropic.Op.sub q9 q27 q26
   let q166 := Tropic.Op.mul q9 q28 q165
   have q167 := Tropic.X.NF.mul _ q28 _ q166 _ _ _ rfl (Tropic.X.NF.atom q9 q28) q145 q164
   have q173 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q161 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q174 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q155 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q175 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q152 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q176 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q152
   have q177 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q9) q156 q153 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q155) q176 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q174 q175 q137
   have q178 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q173 q177 q137
   have q179 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q91
   have q180 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q179 (@Eq.refl Bool true)
   have q181 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q9) q154
   have q182 := @Cash.Proof.preR (Hy ℝ) (Tropic.X.NF.setup q9) q22 q154 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)) q154 1 q181
   have q183 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q182 (@Eq.refl Bool true)
   let q184 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q161
   have q185 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q110 q184
   have q186 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q180 q183 q185
   let q187 := Tropic.Op.mul q9 q28 q59
   let q188 := Tropic.Op.sub q9 q187 q10
   let q189 := Tropic.Op.mul q9 q188 q92
   have q190 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q149 rfl
   have q191 := Tropic.X.NF.mul _ q28 _ q187 _ _ _ (@Eq.refl (Hy ℝ) q187) (Tropic.X.NF.atom q9 q28) (Tropic.X.NF.atom q9 q59) q190
   have q192 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q193 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q154)
   have q194 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q192 q193
   have q195 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q187 q10) q191 (Tropic.X.NF.one q9) q194
   have q196 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (Hy ℝ) q189) q195 (@Eq.refl (Hy ℝ) q92) q186
   have q197 := Tropic.Step.of_zero _ q189 true (Tropic.X.clearEq _ _ q59 q92 rfl q63)
   have q198 := Tropic.X.D.good q9 true q29 true q189 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q184 q110) q196 q197
   have q199 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q161 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q200 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q9) q184 q110 q162 q92 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q199 q97 q137
   have q201 := Tropic.X.D.negate q9 true q29 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q184 q110) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q162 q92) q198 q200
   let q202 := Tropic.Op.mul q9 q188 q113
   have q203 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q89
   have q204 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q203 (@Eq.refl Bool true)
   have q205 := @Cash.Proof.preR _ (Tropic.X.NF.setup q9) q23 _ _ _ 1 q181
   have q206 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q205 (@Eq.refl Bool true)
   let q207 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q89
   have q208 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q207 q156
   have q209 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q204 q206 q208
   have q210 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (Hy ℝ) q202) q195 (@Eq.refl (Hy ℝ) q113) q209
   have q211 := Tropic.Step.of_zero _ q202 false (Tropic.X.clearEq _ _ q59 q113 rfl q63)
   have q212 := Tropic.X.D.good q9 true q29 false q202 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q207 q156) q210 q211
   have q213 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q162 q207
   have q214 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q92 q156
   have q215 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q162 q207) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q156 q92)
   have q216 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q213 q214 q215
   have q217 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q207
   have q218 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q9) q162 q207 q184 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q207 q199 q217
   have q219 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q155 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q220 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q176 q92
   let q221 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q92 q176
   have q222 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q221
   have q223 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q219 q220 q222
   have q224 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q207 q221
   have q225 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q218 q223 q224
   have q227 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q176
   have q228 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q9) q92 q176 q110 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q176 q97 q227
   have q229 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q9) q113 q110 q207 q221 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q176 q176 q96 q228 q227
   have q231 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q152 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q232 := Tropic.X.NF.mul _ q28 q27 q29 _ _ _ rfl (Tropic.X.NF.atom q9 q28) (Tropic.X.NF.atom q9 q27) q148
   have q237 := Tropic.Mag.ofUnit _ _ q15 _ (Tropic.Mag.negUnit _ _ _ q40)
   have q239 := Tropic.Mag.ofUnit _ _ (Ej 0) _ (Tropic.Mag.negUnit _ _ _ q40)
   have q242 := fun (q240 : Tropic.Good q9 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q240)
   have q247 := fun (q238 : Tropic.Cmp q9 q34 q18 q10) => have q243 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q30 0 q18 13 rfl rfl) _ _ (Tropic.spot_intro q9 q30 1 q10 13 rfl rfl) q238 q242 (Tropic.Mag.twoMark q9 (Ej 0)) :);
     have q244 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q30 0 q18 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q239 _ q243) (@Tropic.checked q9 q30 _ 13 rfl (@Eq.refl Bool true)) :); have q245 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q30 5 q13 13 rfl rfl) _ _ (Tropic.spot_intro q9 q30 1 q10 13 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q33) q244 :); have q246 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q30 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q9 q30 5 q13 13 rfl rfl) q33 q12 _ q245 (@Tropic.checked q9 q30 _ 13 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q246 :)
   have q248 := Tropic.Mag.weak q9 q30 q15 q34 q18 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q9 q30 0 q18 13 rfl rfl) q2 (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q9 q30 2 q2 13 rfl rfl)
     (Tropic.Step.cost_ub _ _ q247) q242 (Tropic.Mag.twoMark q9 q15)
   have q249 := Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.cost_ub _ _ q247) q242
   have q250 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q30 2 q2 13 rfl rfl) _ _ (Tropic.spot_intro q9 q30 1 q10 13 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q249 q17
   have q251 := Tropic.Mag.plus _ _ _ _ q237 _ (Tropic.Mag.plus _ _ _ _ q248 _ q250)
   have q252 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q30 0 q18 13 rfl rfl) _ q251 (@Tropic.checked q9 q30 _ 13 rfl (@Eq.refl Bool true))
   have q257 := fun (q255 : ¬Tropic.Cmp q9 q19 q10 q28) => @Iff.mp _ (¬¬Grow q19 1 q28) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@step_size z qi1 m p d b))) (@Iff.mpr _ _ (@Iff.refl _) q255)
   have q261 := fun (q259 : Tropic.Good q9 false false q20) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q259)
   have q282 := fun (q1 : ¬AlmostLE q2 0 q6) => have q65 := (fun (q64 : ¬Tropic.Cmp q9 q2 q10 q27) => q1 (@Iff.mpr _ _ (@Iff.refl _) q64) :); have q66 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q65) q12 :); have q80 := (fun
     (q72 : ¬Tropic.Cmp q9 q34 q27 q73) => have q78 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q77 q72) (Tropic.X.NF.atom q9 q27) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q65) q12 q78 :) :);
     have q87 := (fun (q71 : ¬Tropic.Good q9 true false q27) => have q82 := (Tropic.X.D.good q9 true q73 true q27 q75 (Tropic.X.NF.atom q9 q27) (Tropic.Step.sign_cover _ _ q71) :); have q84 := (Tropic.X.D.negate q9 true q73 q75
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q74) q82 q83 :); have q85 := (Tropic.Step.sign_zero _ q73 (Tropic.Op.maxY q9 q26 q57) (Tropic.X.D.doneNeg _ _ _ _ _ q84 q77 q81) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q80) q66 q85 :) :); have q88 := (Tropic.Step.prod_sign _ _ _ q29 rfl _ _ q70 (Classical.byContradiction q87) :); have q170 := (fun (q168 : ¬Tropic.Good q9 false false q165) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q80) q66 (Tropic.Op.maxComp q9 q26 q57 q168) :); have q171 := (Tropic.Step.prod_right _ q28 _ q166 rfl (Classical.byContradiction q170) :); have q172 := (Tropic.X.D.good _ _ q29 _ _ _ q167
     (Tropic.Step.of_zero _ _ true q171) :); have q226 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q172 q178) (Tropic.X.D.plus _ _ _ _ _ _ q201 q212 q216) q225 :); have q235 := (fun (q55 : ¬Tropic.Cmp q9 q34 q29 q25) =>
     have q106 := (Tropic.X.D.small q9 true q29 true q25 q99 (Tropic.X.NF.atom q9 q25) q55 :); have q108 := (Tropic.X.D.negate q9 true q29 q99 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q98) q106 q107 :);
     have q230 := (Tropic.X.D.plus q9 true q29 q131 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q207 q221) q176 (Tropic.X.D.plus _ _ _ _ _ _ q108 q105 q115) q226 q229 :); have q233 := (Tropic.Step.sign_zero _ _ q88
     (Tropic.X.D.doneNeg _ _ _ _ _ q230 q232 q231) :); (Tropic.Step.prod_nz q9 q28 q27 q29 (@Eq.refl (Hy ℝ) q29) q63 q66 q233 :) :); have q236 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q235)
     (Tropic.Step.prod_nz q9 q28 q27 q29 rfl q63 q66) :); have q253 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q30 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q9 q30 11 q27 13 rfl rfl) (Classical.byContradiction q65) q12 q252 :);
     have q254 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q40) _ q253 :); have q265 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q30 12 q28 13 rfl rfl) _ _ (Tropic.spot_intro q9 q30 11 q27 13 rfl rfl) _ _
     (Tropic.spot_intro q9 q30 13 q29 13 rfl rfl) (@Eq.refl (Hy ℝ) q29) (Tropic.Step.prod_nz q9 q28 q27 q29 rfl q63 q66) :); have q266 := (Tropic.Mag.negUnit q9 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 12))
     (Tropic.Pack.spot (Nat.pow 13 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 13)))) q265 :); have q267 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q30 13 q29 13 rfl rfl) _ _ (Tropic.spot_intro q9 q30 10 q25 13 rfl rfl)
     (Classical.byContradiction q235) (Tropic.Step.prod_nz q9 q28 q27 q29 rfl q63 q66) (Tropic.Mag.twoMark q9 q15) :); have q268 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q266) _ q267 :); have q272 := (fun
     (q258 : Tropic.Cmp q9 q34 q20 q10) => have q262 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q30 3 q20 13 rfl rfl) _ _ (Tropic.spot_intro q9 q30 1 q10 13 rfl rfl) q258 q261 (Tropic.Mag.twoMark q9 q15) :);
     have q263 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q30 3 q20 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q237 _ q262) (@Tropic.checked q9 q30 _ 13 rfl (@Eq.refl Bool true)) :); have q264 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q30 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q9 q30 12 q28 13 rfl rfl) (Classical.byContradiction q257) q12 q263 :); have q269 := (Tropic.Mag.plus _ _ _ _ q254 _ (Tropic.Mag.plus _ _ _ _ q264 _ q268) :);
     have q270 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q30 10 q25 13 rfl rfl) _ _ (Tropic.spot_intro q9 q30 1 q10 13 rfl rfl) q54 q236 _ q269 (@Tropic.checked q9 q30 _ 13 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q270) :) :); have q273 := (Tropic.Mag.weak q9 q30 q15 q34 q20 (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q9 q30 3 q20 13 rfl rfl) q19 (Tropic.Pack.spot (Nat.pow 13 4))
     (Tropic.spot_intro q9 q30 4 q19 13 rfl rfl) (Tropic.Step.cost_ub _ _ q272) q261 (Tropic.Mag.twoMark q9 q15) :); have q274 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.cost_ub _ _ q272) q261 :);
     have q275 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q30 4 q19 13 rfl rfl) _ _ (Tropic.spot_intro q9 q30 1 q10 13 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q274 (@Tropic.Mag.rightMark q9 q15 _ q14 q16) :);
     have q276 := (Tropic.Mag.plus _ _ _ _ q237 _ (Tropic.Mag.plus _ _ _ _ q273 _ q275) :); have q277 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q30 3 q20 13 rfl rfl) _ q276 (@Tropic.checked q9 q30 _ 13 rfl
     (@Eq.refl Bool true)) :); have q278 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q30 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q9 q30 12 q28 13 rfl rfl) (Classical.byContradiction q257) q12 q277 :);
     have q279 := (Tropic.Mag.plus _ _ _ _ q254 _ (Tropic.Mag.plus _ _ _ _ q278 _ q268) :); have q280 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q30 10 q25 13 rfl rfl) _ _
     (Tropic.spot_intro q9 q30 1 q10 13 rfl rfl) q54 q236 _ q279 (@Tropic.checked q9 q30 _ 13 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q53 q280) :)
   exact Classical.byContradiction q282)

set_option maxHeartbeats 4000000 in
private theorem small_slack :
    ((d.pot b.tilt p.base b.n - d.pot b.tilt p.base b.s) / b.step).val
      ≤ₐ[compileScale.v] 0 := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := pot d b.tilt (base p) b.n - pot d b.tilt (base p) b.s
   let q3 := Scale.R.val (q2 / step b)
   have q4 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 10) 14 rfl)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 10) (Ej 14) q7) (@Iff.refl _) q4
   have q9 := Tropic.Step.cmp_link q6 (Scale.v payScale) (Ej 14) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
   let q10 := Ej 0
   let q11 := Tropic.Mag.join q6 q10 (Ej 5)
   let q12 := Ej 6
   let q13 := Tropic.Mag.join q6 q11 q12
   let q14 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q13 (Ej 10)) (Ej 14)) (Scale.v z.G)
   have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q14)
   have q16 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
   have q17 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q16)
   let q18 := Scale.R.val (Scale.res z.G q12)
   let q19 := q12 - q18
   let q20 := Q 510000000
   let q21 := Tropic.Step.cost q6 q20
   let q22 := Tropic.Step.cost q6 (Scale.v compileScale)
   let q23 := Scale.R.val (step b)
   let q24 := Tropic.Op.inv q6 q23
   let q25 := Scale.R.val (pot d b.tilt (base p) b.n)
   let q26 := Scale.R.val (pot d b.tilt (base p) b.s)
   let q27 := q25 - q26
   let q28 := Scale.R.val q2
   let q29 := q28 / q23
   let q30 := q3 - 0
   let q31 := max q30 0
   let q32 := Tropic.Op.inv q6 q18
   have q33 := Input.instLightGMarks z
   let q34 := Scale.R.val (Sector.mass b.s)
   let q35 := Scale.R.val (Sector.mass b.n) - q34
   let q36 := Sector.mass b.n - Sector.mass b.s
   let q37 := tier z 6
   let q38 := Scale.R.val q36 / Scale.R.val q37
   let q39 := Tropic.Step.cost q6 (Scale.v (EjS 6))
   let q40 := q28 - Scale.R.val (q36 / q37)
   let q41 := max q40 0
   have q42 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 3
                                         (fun h => q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => Ej 10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 10)) (Tropic.fork q6 7 (fun h => Ej 14)
                                         fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Ej 50) fun h => q19) (Tropic.fork q6 11 (fun h => q21) fun h => q20)))) (Tropic.fork q6 19 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => q22) (Tropic.fork q6 14 (fun h => Scale.v compileScale) fun h => q23)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q24) fun h => q27) (Tropic.fork q6 18 (fun h => q29) fun h => q31))) (Tropic.fork q6 22
     (Tropic.fork q6 20 (fun h => q18) (Tropic.fork q6 21 (fun h => q32) fun h => q35)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q38) fun h => q39) (Tropic.fork q6 25 (fun h => Scale.v (EjS 6)) fun h => q41)))) }) 2
     (Tropic.Step.cost q6 (Ej 5)) 25 rfl rfl
   have q43 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q44 := @Iff.mp _ (¬Tropic.Cmp q6 q10 (Ej 5) q7) (@Iff.refl _) q43
   let q45 := Tropic.Step.two q6
   have q46 := Tropic.Mag.weak _ _ _ q45 _ _ (@Tropic.spot_intro q6 _ 1 _ 25 rfl rfl) _ _ q42 (Tropic.Step.cost_lb q6 (Ej 5)) (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.twoMark q6 q14)
   have q47 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q42 q17) _ q46
   have q48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 25 rfl rfl))) _ q47
   have q49 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 3
                                         (fun h => q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => Ej 10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 10)) (Tropic.fork q6 7 (fun h => Ej 14)
                                         fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Ej 50) fun h => q19) (Tropic.fork q6 11 (fun h => q21) fun h => q20)))) (Tropic.fork q6 19 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => q22) (Tropic.fork q6 14 (fun h => Scale.v compileScale) fun h => q23)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q24) fun h => q27) (Tropic.fork q6 18 (fun h => q29) fun h => q31))) (Tropic.fork q6 22
     (Tropic.fork q6 20 (fun h => q18) (Tropic.fork q6 21 (fun h => q32) fun h => q35)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q38) fun h => q39) (Tropic.fork q6 25 (fun h => Scale.v (EjS 6)) fun h => q41)))) }) 0 q7 25 rfl rfl
   have q50 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 3
                                         (fun h => q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => Ej 10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 10)) (Tropic.fork q6 7 (fun h => Ej 14)
                                         fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Ej 50) fun h => q19) (Tropic.fork q6 11 (fun h => q21) fun h => q20)))) (Tropic.fork q6 19 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => q22) (Tropic.fork q6 14 (fun h => Scale.v compileScale) fun h => q23)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q24) fun h => q27) (Tropic.fork q6 18 (fun h => q29) fun h => q31))) (Tropic.fork q6 22
     (Tropic.fork q6 20 (fun h => q18) (Tropic.fork q6 21 (fun h => q32) fun h => q35)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q38) fun h => q39) (Tropic.fork q6 25 (fun h => Scale.v (EjS 6)) fun h => q41)))) }) 1 (Ej 5) 25 rfl rfl
   have q51 := Tropic.checked q6 ({ base := 25, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 3 (fun h =>
                                      q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => Ej 10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 10)) (Tropic.fork q6 7 (fun h => Ej 14) fun h =>
                                      Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Ej 50) fun h => q19) (Tropic.fork q6 11 (fun h => q21) fun h => q20)))) (Tropic.fork q6 19 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => q22) (Tropic.fork q6 14 (fun h => Scale.v compileScale) fun h => q23)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q24) fun h => q27) (Tropic.fork q6 18 (fun h => q29) fun h => q31))) (Tropic.fork q6 22
     (Tropic.fork q6 20 (fun h => q18) (Tropic.fork q6 21 (fun h => q32) fun h => q35)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q38) fun h => q39) (Tropic.fork q6 25 (fun h => Scale.v (EjS 6)) fun h => q41)))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))))) 25 rfl rfl
   have q52 := Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ q50 q44 q9 _ q48 q51
   have q53 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 6 rfl)
   have q54 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 5) q12 q7) (@Iff.refl _) q53
   have q55 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 3
                                         (fun h => q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => Ej 10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 10)) (Tropic.fork q6 7 (fun h => Ej 14)
                                         fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Ej 50) fun h => q19) (Tropic.fork q6 11 (fun h => q21) fun h => q20)))) (Tropic.fork q6 19 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => q22) (Tropic.fork q6 14 (fun h => Scale.v compileScale) fun h => q23)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q24) fun h => q27) (Tropic.fork q6 18 (fun h => q29) fun h => q31))) (Tropic.fork q6 22
     (Tropic.fork q6 20 (fun h => q18) (Tropic.fork q6 21 (fun h => q32) fun h => q35)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q38) fun h => q39) (Tropic.fork q6 25 (fun h => Scale.v (EjS 6)) fun h => q41)))) }) 3 q12 25 rfl rfl
   have q56 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 3
                                         (fun h => q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => Ej 10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 10)) (Tropic.fork q6 7 (fun h => Ej 14)
                                         fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Ej 50) fun h => q19) (Tropic.fork q6 11 (fun h => q21) fun h => q20)))) (Tropic.fork q6 19 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => q22) (Tropic.fork q6 14 (fun h => Scale.v compileScale) fun h => q23)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q24) fun h => q27) (Tropic.fork q6 18 (fun h => q29) fun h => q31))) (Tropic.fork q6 22
     (Tropic.fork q6 20 (fun h => q18) (Tropic.fork q6 21 (fun h => q32) fun h => q35)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q38) fun h => q39) (Tropic.fork q6 25 (fun h => Scale.v (EjS 6)) fun h => q41)))) }) 4
     (Tropic.Step.cost q6 q12) 25 rfl rfl
   have q57 := Tropic.Mag.weak _ _ _ q45 _ _ q55 _ _ q56 (Tropic.Step.cost_lb q6 q12) (Tropic.Step.cmp_z _ _ _ _ q54) (Tropic.Mag.twoMark q6 q14)
   have q58 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q14 q12 _ (@Tropic.spot_intro q6 _ 4 _ 25 rfl rfl) (@Tropic.Mag.rightMark q6 q14 q11 q12 q16)) _ q57
   have q59 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.ofOne q6 _ _ q49)) _ q58
   have q60 := Tropic.checked q6 ({ base := 25, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 3 (fun h =>
                                      q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => Ej 10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 10)) (Tropic.fork q6 7 (fun h => Ej 14) fun h =>
                                      Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Ej 50) fun h => q19) (Tropic.fork q6 11 (fun h => q21) fun h => q20)))) (Tropic.fork q6 19 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => q22) (Tropic.fork q6 14 (fun h => Scale.v compileScale) fun h => q23)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q24) fun h => q27) (Tropic.fork q6 18 (fun h => q29) fun h => q31))) (Tropic.fork q6 22
     (Tropic.fork q6 20 (fun h => q18) (Tropic.fork q6 21 (fun h => q32) fun h => q35)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q38) fun h => q39) (Tropic.fork q6 25 (fun h => Scale.v (EjS 6)) fun h => q41)))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))) 25 rfl rfl
   have q61 := Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ q55 q54 q9 _ q59 q60
   have q62 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 10 rfl)
   have q63 := @Iff.mp _ (¬Tropic.Cmp q6 q12 (Ej 10) q7) (@Iff.refl _) q62
   have q64 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 3
                                         (fun h => q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => Ej 10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 10)) (Tropic.fork q6 7 (fun h => Ej 14)
                                         fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Ej 50) fun h => q19) (Tropic.fork q6 11 (fun h => q21) fun h => q20)))) (Tropic.fork q6 19 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => q22) (Tropic.fork q6 14 (fun h => Scale.v compileScale) fun h => q23)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q24) fun h => q27) (Tropic.fork q6 18 (fun h => q29) fun h => q31))) (Tropic.fork q6 22
     (Tropic.fork q6 20 (fun h => q18) (Tropic.fork q6 21 (fun h => q32) fun h => q35)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q38) fun h => q39) (Tropic.fork q6 25 (fun h => Scale.v (EjS 6)) fun h => q41)))) }) 5
     (Ej 10) 25 rfl rfl
   have q65 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 3
                                         (fun h => q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => Ej 10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 10)) (Tropic.fork q6 7 (fun h => Ej 14)
                                         fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Ej 50) fun h => q19) (Tropic.fork q6 11 (fun h => q21) fun h => q20)))) (Tropic.fork q6 19 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => q22) (Tropic.fork q6 14 (fun h => Scale.v compileScale) fun h => q23)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q24) fun h => q27) (Tropic.fork q6 18 (fun h => q29) fun h => q31))) (Tropic.fork q6 22
     (Tropic.fork q6 20 (fun h => q18) (Tropic.fork q6 21 (fun h => q32) fun h => q35)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q38) fun h => q39) (Tropic.fork q6 25 (fun h => Scale.v (EjS 6)) fun h => q41)))) }) 6
     (Tropic.Step.cost q6 (Ej 10)) 25 rfl rfl
   have q66 := Tropic.Mag.weak _ _ _ q45 _ _ q64 _ _ q65 (Tropic.Step.cost_lb q6 (Ej 10)) (Tropic.Step.cmp_z _ _ _ _ q63) (Tropic.Mag.twoMark q6 q14)
   have q67 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q14 _ _ (@Tropic.spot_intro q6 _ 6 _ 25 rfl rfl) (@Tropic.Mag.rightMark q6 q14 q13 _ (Tropic.Mag.leftMark _ _ _ _ q15))) _ q66
   have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.ofOne q6 _ _ q49)) _ q67
   have q69 := Tropic.checked q6 ({ base := 25, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 3 (fun h =>
                                      q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => Ej 10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 10)) (Tropic.fork q6 7 (fun h => Ej 14) fun h =>
                                      Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Ej 50) fun h => q19) (Tropic.fork q6 11 (fun h => q21) fun h => q20)))) (Tropic.fork q6 19 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => q22) (Tropic.fork q6 14 (fun h => Scale.v compileScale) fun h => q23)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q24) fun h => q27) (Tropic.fork q6 18 (fun h => q29) fun h => q31))) (Tropic.fork q6 22
     (Tropic.fork q6 20 (fun h => q18) (Tropic.fork q6 21 (fun h => q32) fun h => q35)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q38) fun h => q39) (Tropic.fork q6 25 (fun h => Scale.v (EjS 6)) fun h => q41)))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))))) 25 rfl rfl
   have q70 := Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ q64 q63 q9 _ q68 q69
   have q71 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q52 q61) q70
   have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.ofOne q6 _ _ q49)) _ (@Tropic.Mag.plus q6 _ q14 _ (@Tropic.Mag.marked q6 _ q14 _ _ (@Tropic.spot_intro q6 _ 8 _ 25 rfl rfl)
     (@Tropic.Mag.rightMark q6 q14 _ _ q15)) _ (@Tropic.Mag.weak q6 _ q14 q45 _ _ (@Tropic.spot_intro q6 _ 7 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 8 _ 25 rfl rfl) (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q8)
     (Tropic.Mag.twoMark q6 q14)))
   have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ (@Tropic.spot_intro q6 _ 7 _ 25 rfl rfl) q8 q9 _ q72 (@Tropic.checked q6 _ _ 25 rfl rfl)
   have q74 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 50 rfl)
   have q75 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 14) (Ej 50) q7) (@Iff.refl _) q74
   have q76 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 9 _ 25 rfl rfl) _ _ q49 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q75) (@Tropic.Mag.rightMark q6 q14 _ _ (Tropic.Mag.rootMark q6 q14))
   have q77 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 3
                                         (fun h => q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => Ej 10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 10)) (Tropic.fork q6 7 (fun h => Ej 14)
                                         fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Ej 50) fun h => q19) (Tropic.fork q6 11 (fun h => q21) fun h => q20)))) (Tropic.fork q6 19 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => q22) (Tropic.fork q6 14 (fun h => Scale.v compileScale) fun h => q23)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q24) fun h => q27) (Tropic.fork q6 18 (fun h => q29) fun h => q31))) (Tropic.fork q6 22
     (Tropic.fork q6 20 (fun h => q18) (Tropic.fork q6 21 (fun h => q32) fun h => q35)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q38) fun h => q39) (Tropic.fork q6 25 (fun h => Scale.v (EjS 6)) fun h => q41)))) }) 9
     (Ej 50) 25 rfl rfl
   have q78 := Tropic.checked q6 ({ base := 25, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 3 (fun h =>
                                      q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => Ej 10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 10)) (Tropic.fork q6 7 (fun h => Ej 14) fun h =>
                                      Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Ej 50) fun h => q19) (Tropic.fork q6 11 (fun h => q21) fun h => q20)))) (Tropic.fork q6 19 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => q22) (Tropic.fork q6 14 (fun h => Scale.v compileScale) fun h => q23)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q24) fun h => q27) (Tropic.fork q6 18 (fun h => q29) fun h => q31))) (Tropic.fork q6 22
     (Tropic.fork q6 20 (fun h => q18) (Tropic.fork q6 21 (fun h => q32) fun h => q35)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q38) fun h => q39) (Tropic.fork q6 25 (fun h => Scale.v (EjS 6)) fun h => q41)))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) 25 rfl rfl
   have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ q77 q75 q9 _ q76 q78
   have q80 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q71 q73) q79
   have q83 := fun (q81 : ¬Tropic.Cmp q6 (Scale.v z.G) q12 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q6 q14 _ _ q80 (@Tropic.Mag.forceOut q6 _ q14 _ q7 _ q49 q12 _ q55 q81 q9 _ q59 q60))
   have q84 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q12) (Classical.byContradiction q83)
   have q85 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.G) q7 q19) (@Iff.refl _) q84
   let q87 := Tropic.Step.zero q6
   let q91 := Scale.R.val (dim p.V)
   have q93 := fun (q90 : Tropic.Good q6 false false q91) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q91) (¬Tropic.Good q6 true true q91) (Tropic.Op.ltNot q6 q87 q91) (@Iff.mp _ _ (@RTrop.lt _ _ _) (@And.left _ _
     (@tape_size z qi1 m p))) (Tropic.Step.of_zero q6 q91 true q90)
   have q95 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 38)
   let q96 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 40) (Scale.R.val q37)
   let q97 := Tropic.Op.inv q6 q96
   let q101 := Tropic.Op.sub q6 q31 q87
   have q104 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q105 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) _ (Tropic.Op.subRow q6 q31 q87) (Tropic.X.NF.atom q6 q31) (@Eq.refl (Hy ℝ) q87) q104
   let q110 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   have q111 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q110
   have q112 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q25 _ _ _ 1 q111
   have q113 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q112 (@Eq.refl Bool true)
   have q114 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q26 _ _ _ 1 q111
   have q115 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q114 rfl
   have q116 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 (nat_lit 1) q110)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
     (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q26 (nat_lit 1) q110))
   have q117 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q113 q115 q116
   have q118 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q119 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
   have q120 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q119
   have q121 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q118 q120
   have q122 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q25 q26) (Tropic.X.NF.atom q6 q25) (Tropic.X.NF.atom q6 q26) q121
   have q123 := Tropic.X.NF.mul _ q27 _ q29 _ _ _ (Tropic.Op.divRow q6 q27 q23) q122 (Tropic.X.NF.atom q6 q24) q117
   have q125 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
   have q126 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q26 (nat_lit 1) q110) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q127 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 (nat_lit 1) q110) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q128 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q126 q127 q125
   have q129 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q26 (nat_lit 1) q110))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 (nat_lit 1) q110)))
   have q130 := Tropic.X.NF.sub q6 q29 q87 q30 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q26 (nat_lit 1) q110))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 (nat_lit 1) q110))) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6)
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q26 (nat_lit 1) q110)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q6) q25 (nat_lit 1) q110))) (Tropic.Op.subRow q6 q29 q87) q123 (@Eq.refl (Hy ℝ) q87) q129
   have q131 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q26 (nat_lit 1) q110) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q132 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 (nat_lit 1) q110) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q133 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q132 q104
   have q134 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q135 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q131 q133 q134
   have q136 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q31 q30) (Tropic.X.NF.atom q6 q31) q130 q135
   have q141 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q142 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q141 q132 q125
   have q143 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q131 q142 q125
   have q145 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q146 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q132 q145
   have q147 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q148 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q131 q146 q147
   have q150 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q157 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   have q158 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q157
   have q159 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q34 _ _ _ 1 q158
   have q160 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q159 (@Eq.refl Bool true)
   have q161 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) (Scale.R.val (Sector.mass b.n)) _ _ _ 1 q158
   have q162 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q161 rfl
   let q163 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q34 (nat_lit 1) q157
   let q164 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (Sector.mass b.n)) (nat_lit 1) q157
   have q165 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q163) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q164)
   have q166 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q160 q162 q165
   have q167 := Tropic.Op.subRow q6 (Scale.R.val (Sector.mass b.n)) q34
   have q168 := Tropic.X.NF.atom q6 (Scale.R.val (Sector.mass b.n))
   have q169 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q170 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Scale.R.val (Sector.mass b.n)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   have q171 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q170)
   have q172 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q169 q171
   have q173 := Tropic.X.NF.sub _ _ _ _ _ _ _ q167 q168 (Tropic.X.NF.atom q6 q34) q172
   have q174 := Tropic.X.NF.mul _ q35 _ q38 _ _ _ (Tropic.Op.divRow q6 q35 q18) q173 (Tropic.X.NF.atom q6 q32) q166
   let q175 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   have q176 := Tropic.Op.scaleMul q6 40 q18 q96 1 40 rfl (Tropic.Op.castRow q6 40)
   have q177 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q175
   have q178 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) q177 rfl
   let q179 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q175
   have q180 := Tropic.X.NF.scale q6 q18 q96 q179 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨40, 0, 0⟩) q175) 0 40 39 0 rfl q176 (Tropic.X.NF.atom q6 q18) q178
   have q182 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 39⟩) (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) q177 rfl
   let q186 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q164) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q163)
   have q188 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q164 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q189 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q163 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q190 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q188 q189 q125
   let q192 := Tropic.Mag.join q6 q13 (Scale.v feeScale)
   have q193 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q192)
   have q194 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q193)
   have q195 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q42 q194) _ (@Tropic.Mag.weak q6 _ q192 q45 _ _ q50 _ _ q42 (Tropic.Step.cost_lb q6 (Ej 5)) (Tropic.Step.cmp_z _ _ _ _ q44) (@Tropic.Mag.twoMark q6 q192))
   have q196 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q49)) _ q195
   have q197 := Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ q50 q44 q9 _ q196 q51
   have q198 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q192 _ (@Tropic.Mag.ofOne q6 _ _ q49)) _ (@Tropic.Mag.plus q6 _ q192 _ (@Tropic.Mag.marked q6 _ q192 q12 _ q56 (@Tropic.Mag.rightMark q6 q192 q11 q12 q193)) _
     (@Tropic.Mag.weak q6 _ q192 q45 q12 _ q55 _ _ q56 (Tropic.Step.cost_lb q6 q12) (Tropic.Step.cmp_z _ _ _ _ q54) (@Tropic.Mag.twoMark q6 q192)))
   have q199 := Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ q55 q54 q9 _ q198 q60
   have q200 := Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ q64 q63 q9 _ (@Tropic.Mag.weak q6 _ q192 _ _ _ q64 q7 _ q49 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q63) (@Tropic.Mag.rightMark q6 q192 q13 _
     (Tropic.Mag.rootMark q6 q192))) (@Tropic.checked q6 _ _ 25 rfl (@Eq.refl Bool true))
   have q201 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q197 q199) q200
   have q207 := Iff.mp (@RTrop.lt z.G 0 (step b)) (@And.left _ _ (@step_size z qi1 m p d b))
   have q211 := fun (q206 : Tropic.Good q6 false false q23) => have q208 := (Iff.mpr (Tropic.Step.inv_good q6 q23 q24 rfl false false) q206 :); have q209 := (Iff.mp (Tropic.Step.inv_good q6 q23 q24 rfl true true)
     (Tropic.Step.of_zero _ _ true q208) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q23) (¬Tropic.Good q6 true true q23) (Tropic.Op.ltNot q6 q87 q23) q207 q209 :)
   have q212 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 3
                                          (fun h => q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => Ej 10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 10)) (Tropic.fork q6 7 (fun h => Ej 14)
                                          fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Ej 50) fun h => q19) (Tropic.fork q6 11 (fun h => q21) fun h => q20)))) (Tropic.fork q6 19 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => q22) (Tropic.fork q6 14 (fun h => Scale.v compileScale) fun h => q23)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q24) fun h => q27) (Tropic.fork q6 18 (fun h => q29) fun h => q31))) (Tropic.fork q6 22
     (Tropic.fork q6 20 (fun h => q18) (Tropic.fork q6 21 (fun h => q32) fun h => q35)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q38) fun h => q39) (Tropic.fork q6 25 (fun h => Scale.v (EjS 6)) fun h => q41)))) }) 15 q23 25 rfl rfl
   have q213 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 3
                                          (fun h => q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => Ej 10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 10)) (Tropic.fork q6 7 (fun h => Ej 14)
                                          fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Ej 50) fun h => q19) (Tropic.fork q6 11 (fun h => q21) fun h => q20)))) (Tropic.fork q6 19 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => q22) (Tropic.fork q6 14 (fun h => Scale.v compileScale) fun h => q23)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q24) fun h => q27) (Tropic.fork q6 18 (fun h => q29) fun h => q31))) (Tropic.fork q6 22
     (Tropic.fork q6 20 (fun h => q18) (Tropic.fork q6 21 (fun h => q32) fun h => q35)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q38) fun h => q39) (Tropic.fork q6 25 (fun h => Scale.v (EjS 6)) fun h => q41)))) }) 16 q24 25 rfl rfl
   have q214 := Tropic.Mag.ofInv _ _ _ _ q212 _ _ q213 (@Eq.refl (Hy ℝ) q24) q211
   have q215 := Tropic.Mag.ofUnit _ _ q192 _ (Tropic.Mag.negUnit _ _ _ q214)
   have q221 := fun (q219 : Tropic.Good q6 false false q22) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q219)
   have q227 := fun (q218 : Tropic.Cmp q6 q45 q22 q7) => have q222 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 13 q22 25 rfl rfl) _ _ q49 q218 q221 (Tropic.Mag.twoMark q6 q10) :); have q223 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q6 _ q10 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q49))) _ q222 :); have q224 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 13 q22 25 rfl rfl) _ q223 (@Tropic.checked q6 _ _ 25 rfl
     (@Eq.refl Bool true)) :); have q225 := (Tropic.Mag.weak _ _ _ _ _ _ q50 _ _ q49 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q44) q224 :); have q226 := (Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ q50 q44 q9 _ q225
     (@Tropic.checked q6 _ _ 25 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q226 :)
   have q228 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 3
                                          (fun h => q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => Ej 10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 10)) (Tropic.fork q6 7 (fun h => Ej 14)
                                          fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Ej 50) fun h => q19) (Tropic.fork q6 11 (fun h => q21) fun h => q20)))) (Tropic.fork q6 19 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => q22) (Tropic.fork q6 14 (fun h => Scale.v compileScale) fun h => q23)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q24) fun h => q27) (Tropic.fork q6 18 (fun h => q29) fun h => q31))) (Tropic.fork q6 22
     (Tropic.fork q6 20 (fun h => q18) (Tropic.fork q6 21 (fun h => q32) fun h => q35)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q38) fun h => q39) (Tropic.fork q6 25 (fun h => Scale.v (EjS 6)) fun h => q41)))) }) 13 q22 25 rfl rfl
   have q229 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 3
                                          (fun h => q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => Ej 10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 10)) (Tropic.fork q6 7 (fun h => Ej 14)
                                          fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Ej 50) fun h => q19) (Tropic.fork q6 11 (fun h => q21) fun h => q20)))) (Tropic.fork q6 19 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => q22) (Tropic.fork q6 14 (fun h => Scale.v compileScale) fun h => q23)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q24) fun h => q27) (Tropic.fork q6 18 (fun h => q29) fun h => q31))) (Tropic.fork q6 22
     (Tropic.fork q6 20 (fun h => q18) (Tropic.fork q6 21 (fun h => q32) fun h => q35)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q38) fun h => q39) (Tropic.fork q6 25 (fun h => Scale.v (EjS 6)) fun h => q41)))) }) 14
     (Scale.v compileScale) 25 rfl rfl
   have q230 := Tropic.Mag.weak _ _ _ q45 _ _ q228 _ _ q229 (Tropic.Step.cost_ub _ _ q227) q221 (Tropic.Mag.twoMark q6 q192)
   have q231 := Tropic.Mag.plus _ _ _ _ q230 _ (@Tropic.Mag.weak q6 _ q192 _ _ _ q229 q7 _ q49 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q6 q45 q22 _ (Tropic.Step.cost_ub _ _ q227) q221) q194)
   have q232 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q192 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q49))) _ q231
   have q233 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 13 q22 25 rfl rfl) _ q232 (@Tropic.checked q6 _ _ 25 rfl (@Eq.refl Bool true))
   have q237 := fun (q235 : ¬Tropic.Cmp q6 (Scale.v (EjS 6)) q7 q23) => @Iff.mp _ (¬¬Grow (Scale.v (EjS 6)) 1 q23) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@step_size z qi1 m p d b))) (@Iff.mpr _ _ (@Iff.refl _) q235)
   have q239 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q11 _ _ q42 (@Tropic.Mag.rightMark q6 q11 q10 _ (@Tropic.Mag.rootMark q6 q11))) _ (@Tropic.Mag.weak q6 _ q11 q45 _ _ q50 _ _ q42 (Tropic.Step.cost_lb q6 (Ej 5))
     (Tropic.Step.cmp_z _ _ _ _ q44) (@Tropic.Mag.twoMark q6 q11))
   have q240 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q11 _ (@Tropic.Mag.ofOne q6 _ _ q49)) _ q239
   have q241 := Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ q50 q44 q9 _ q240 q51
   have q244 := fun (q242 : Tropic.Good q6 false false q39) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q242)
   have q251 := fun (q238 : Tropic.Cmp q6 q45 q39 q7) => have q245 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 24 q39 25 rfl rfl) _ _ q49 q238 q244 (Tropic.Mag.twoMark q6 q11) :); have q246 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q6 _ q11 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q49))) _ q245 :); have q247 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 24 q39 25 rfl rfl) _ q246 (@Tropic.checked q6 _ _ 25 rfl
     (@Eq.refl Bool true)) :); have q248 := (Tropic.Mag.weak _ _ _ _ _ _ q55 _ _ q49 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q54) q247 :); have q249 := (Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ q55 q54 q9 _ q248
     (@Tropic.checked q6 _ _ 25 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q241 q249) :)
   have q252 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 3
                                          (fun h => q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => Ej 10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 10)) (Tropic.fork q6 7 (fun h => Ej 14)
                                          fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Ej 50) fun h => q19) (Tropic.fork q6 11 (fun h => q21) fun h => q20)))) (Tropic.fork q6 19 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => q22) (Tropic.fork q6 14 (fun h => Scale.v compileScale) fun h => q23)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q24) fun h => q27) (Tropic.fork q6 18 (fun h => q29) fun h => q31))) (Tropic.fork q6 22
     (Tropic.fork q6 20 (fun h => q18) (Tropic.fork q6 21 (fun h => q32) fun h => q35)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q38) fun h => q39) (Tropic.fork q6 25 (fun h => Scale.v (EjS 6)) fun h => q41)))) }) 24 q39 25 rfl rfl
   have q253 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 3
                                          (fun h => q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => Ej 10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 10)) (Tropic.fork q6 7 (fun h => Ej 14)
                                          fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Ej 50) fun h => q19) (Tropic.fork q6 11 (fun h => q21) fun h => q20)))) (Tropic.fork q6 19 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => q22) (Tropic.fork q6 14 (fun h => Scale.v compileScale) fun h => q23)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q24) fun h => q27) (Tropic.fork q6 18 (fun h => q29) fun h => q31))) (Tropic.fork q6 22
     (Tropic.fork q6 20 (fun h => q18) (Tropic.fork q6 21 (fun h => q32) fun h => q35)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q38) fun h => q39) (Tropic.fork q6 25 (fun h => Scale.v (EjS 6)) fun h => q41)))) }) 25 (Scale.v
     (EjS 6)) 25 rfl rfl
   have q254 := Tropic.Mag.weak _ _ _ q45 _ _ q252 _ _ q253 (Tropic.Step.cost_ub _ _ q251) q244 (Tropic.Mag.twoMark q6 q192)
   have q255 := Tropic.Mag.plus _ _ _ _ q254 _ (@Tropic.Mag.weak q6 _ q192 q12 _ _ q253 q7 _ q49 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q6 q45 q39 _ (Tropic.Step.cost_ub _ _ q251) q244)
     (@Tropic.Mag.rightMark q6 q192 q11 q12 q193))
   have q256 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q192 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q49))) _ q255
   have q257 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 24 q39 25 rfl rfl) _ q256 (@Tropic.checked q6 _ _ 25 rfl (@Eq.refl Bool true))
   have q258 := Tropic.Mag.weak _ _ _ _ _ _ q49 _ _ q212 (Classical.byContradiction q237) q9 q257
   have q264 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q41 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q265 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
   have q266 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q119 q265
   have q267 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q164 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q268 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q119
   have q269 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q267 q268
   have q270 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q163 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q271 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q265
   have q272 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q270 q271
   have q273 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q269 q272 q266
   have q274 := Tropic.X.NF.sub q6 q27 q38 q40 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q119 q265) q186 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q164) q119) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q163) q265)) (Tropic.Op.subRow q6 q27 q38) q122 q174 q273
   have q275 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q276 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q188 q275 q125
   have q277 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q278 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q41 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q279 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q277 q278
   have q280 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q41 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q281 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q189 q279 q280
   have q282 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q276 q281 q280
   have q283 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q41 q40) (Tropic.X.NF.atom q6 q41) q274 q282
   have q284 := Tropic.X.D.good _ true q27 false _ _ q283 (Tropic.Op.maxX q6 q40 q87)
   have q285 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q41 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q286 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q287 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q285 q286
   have q288 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q163) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q26
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q289 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q287 q288
   have q290 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q164) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q163)
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
   have q291 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q289 q290
   have q293 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q294 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q267 q293
   have q295 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q270 q286
   have q296 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q297 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q294 q295 q296
   have q299 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q275 q277 q125
   have q302 := fun (q300 : ¬Tropic.Good q6 true false q24) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q23) (¬Tropic.Good q6 true true q23) (Tropic.Op.ltNot q6 q87 q23) q207 (@Iff.mp _ _
     (Tropic.Step.inv_good q6 q23 q24 rfl true true) (@Tropic.Step.sign_cover q6 q24 q300))
   have q317 := fun (q315 : ¬Tropic.Good q6 true false q91) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q91) (¬Tropic.Good q6 true true q91) (Tropic.Op.ltNot q6 q87 q91) (@Iff.mp _ _ (@RTrop.lt _ _ _) (@And.left _ _
     (@tape_size z qi1 m p))) (Tropic.Step.sign_cover _ _ q315)
   let q321 := q91 / Scale.R.val (40 * q37)
   have q326 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 _ q11 _ (@Tropic.Mag.ofUnit q6 _ q11 _ (@Tropic.Mag.ofOne q6 _ _ q49)) 2) _ (@Tropic.Mag.ofUnit q6 _ q11 _ (Tropic.Mag.negUnit _ _ _ q214))
   have q327 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q11 q45 q22 _ q228 _ _ q229 (Tropic.Step.cost_ub _ _ q227) q221 (Tropic.Mag.twoMark q6 q11)) _ (@Tropic.Mag.weak q6 _ q11 _ _ _ q229 q7 _ q49 (@And.left _ _ (@EjS_cmp _))
     (@Tropic.Step.cmp_link q6 q45 q22 _ (Tropic.Step.cost_ub _ _ q227) q221) (@Tropic.Mag.rightMark q6 q11 q10 _ (@Tropic.Mag.rootMark q6 q11)))
   have q328 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q11 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q49))) _ q327
   have q329 := Tropic.Mag.forceMark _ _ _ _ _ q228 _ q328 (@Tropic.checked q6 _ _ 25 rfl (@Eq.refl Bool true))
   have q331 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 3
                                          (fun h => q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => Ej 10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 10)) (Tropic.fork q6 7 (fun h => Ej 14)
                                          fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Ej 50) fun h => q19) (Tropic.fork q6 11 (fun h => q21) fun h => q20)))) (Tropic.fork q6 19 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => q22) (Tropic.fork q6 14 (fun h => Scale.v compileScale) fun h => q23)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q24) fun h => q27) (Tropic.fork q6 18 (fun h => q29) fun h => q31))) (Tropic.fork q6 22
     (Tropic.fork q6 20 (fun h => q18) (Tropic.fork q6 21 (fun h => q32) fun h => q35)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q38) fun h => q39) (Tropic.fork q6 25 (fun h => Scale.v (EjS 6)) fun h => q41)))) }) 20 q18 25 rfl rfl
   have q332 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 3
                                          (fun h => q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => Ej 10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 10)) (Tropic.fork q6 7 (fun h => Ej 14)
                                          fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Ej 50) fun h => q19) (Tropic.fork q6 11 (fun h => q21) fun h => q20)))) (Tropic.fork q6 19 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => q22) (Tropic.fork q6 14 (fun h => Scale.v compileScale) fun h => q23)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q24) fun h => q27) (Tropic.fork q6 18 (fun h => q29) fun h => q31))) (Tropic.fork q6 22
     (Tropic.fork q6 20 (fun h => q18) (Tropic.fork q6 21 (fun h => q32) fun h => q35)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q38) fun h => q39) (Tropic.fork q6 25 (fun h => Scale.v (EjS 6)) fun h => q41)))) }) 21 q32 25 rfl rfl
   have q348 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 3
                                          (fun h => q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => Ej 10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 10)) (Tropic.fork q6 7 (fun h => Ej 14)
                                          fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Ej 50) fun h => q19) (Tropic.fork q6 11 (fun h => q21) fun h => q20)))) (Tropic.fork q6 19 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => q22) (Tropic.fork q6 14 (fun h => Scale.v compileScale) fun h => q23)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q24) fun h => q27) (Tropic.fork q6 18 (fun h => q29) fun h => q31))) (Tropic.fork q6 22
     (Tropic.fork q6 20 (fun h => q18) (Tropic.fork q6 21 (fun h => q32) fun h => q35)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q38) fun h => q39) (Tropic.fork q6 25 (fun h => Scale.v (EjS 6)) fun h => q41)))) }) 17 q27 25 rfl rfl
   have q349 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 3
                                          (fun h => q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => Ej 10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 10)) (Tropic.fork q6 7 (fun h => Ej 14)
                                          fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Ej 50) fun h => q19) (Tropic.fork q6 11 (fun h => q21) fun h => q20)))) (Tropic.fork q6 19 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => q22) (Tropic.fork q6 14 (fun h => Scale.v compileScale) fun h => q23)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q24) fun h => q27) (Tropic.fork q6 18 (fun h => q29) fun h => q31))) (Tropic.fork q6 22
     (Tropic.fork q6 20 (fun h => q18) (Tropic.fork q6 21 (fun h => q32) fun h => q35)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q38) fun h => q39) (Tropic.fork q6 25 (fun h => Scale.v (EjS 6)) fun h => q41)))) }) 23 q38 25 rfl rfl
   have q365 := fun (q361 : Tropic.Cmp q6 q45 q12 q19) => have q362 := (Tropic.Step.cmp_link _ _ _ _ q361 (Tropic.Step.cmp_z _ _ _ _ q54) :); have q363 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q6 _ 10 q19 25 rfl rfl) _ _ q49 q85 q362 _ (@Tropic.Mag.plus q6 _ q14 _ (@Tropic.Mag.strong q6 _ q14 _ q7 _ q49 q12 _ q55 q54 q9) _ (@Tropic.Mag.weak q6 _ q14 q45 q12 _ q55 q19 _
     (@Tropic.spot_intro q6 _ 10 q19 25 rfl rfl) q361 (Tropic.Step.cmp_z _ _ _ _ q54) (Tropic.Mag.twoMark q6 q14))) (@Tropic.checked q6 _ _ 25 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q80 q363) :)
   let q366 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q175)
   have q367 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q175 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q368 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q369 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q367 q368
   have q370 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q12 q18) (Tropic.X.NF.atom q6 q12) (Tropic.X.NF.atom q6 q18) q369
   have q371 := Tropic.X.D.small q6 false q12 false q19 q366 q370 q365
   have q372 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q175 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q373 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q372 q368
   have q375 := fun (q359 : ¬Tropic.Cmp q6 q45 q12 q18) => have q360 := (Tropic.X.D.small q6 false q12 false q18 q179 (Tropic.X.NF.atom q6 q18) q359 :); have q374 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q360 q371 q373)
     (Tropic.X.NF.atom q6 q12) :); (Tropic.Step.cmp_z _ _ _ _ q54 q374 :)
   have q376 := Tropic.Mag.weak _ _ _ _ _ _ q55 _ _ q331 (Classical.byContradiction q375) (Tropic.Step.cmp_z _ _ _ _ q54) (Tropic.Mag.twoMark q6 q11)
   have q383 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
   have q384 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 8, 0⟩) (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) q383 rfl
   have q385 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q97 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
   have q386 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q91 _ _ _ 1 q385
   have q387 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q386 (@Eq.refl Bool true)
   have q388 := Tropic.X.NF.mul _ q91 _ q321 _ _ _ (Tropic.Op.divRow q6 q91 q96) (Tropic.X.NF.atom q6 q91) (Tropic.X.NF.atom q6 q97) q387
   let q393 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q91 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q97 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q6))))
   have q395 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q91 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q97 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q396 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) q395 (@Eq.refl Bool true)
   have q397 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   let q398 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q36) (@Scale.R.val z.G 8)
   let q399 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 7⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
   let q400 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 7⟩) q170
   let q401 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q399 q400
   have q402 := Tropic.Op.flipMul q6 q35 (Tropic.Op.inv q6 8) q398 (Tropic.Op.divRow q6 q35 8)
   have q403 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 8)
   have q404 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
   have q405 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 7⟩) (⟨0, 1, 0⟩) (⟨0, 1, 7⟩) q404 rfl
   have q406 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q170
   have q407 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) q406 rfl
   have q408 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q399 q400
   have q409 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q405 q407 q408
   have q410 := Tropic.X.NF.scale q6 q35 q398 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q170)) q401 7 1 0 7 (@Eq.refl Bool true) (Tropic.Op.scaleMul _ _ _ _ _ _ q402 q403) q173 q409
   have q411 := @Eq.refl (Hy ℝ) (Scale.R.val (q36 / 8) + Scale.R.val (dim p.V / (40 * q37)))
   have q412 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q399 q393
   have q413 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q393 q399) q400
   have q414 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q412 q413
   have q415 := Tropic.X.NF.add q6 q398 q321 (Scale.R.val (q36 / 8) + Scale.R.val (dim p.V / (40 * q37))) q401 q393 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q6) q393 q399) q400) q411 q410 q388 q414
   have q416 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q393 q399
   have q417 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q418 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q399
   have q419 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q417 q418
   have q420 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q419 q416
   have q421 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q420 q413
   have q422 := Tropic.X.NF.sub _ _ _ _ _ _ _ (@Tropic.Op.subRow q6 _ q23) q415 (Tropic.X.NF.atom q6 q23) q421
   have q423 := @Iff.mp (Scale.R.val (q36 / 8 + dim p.V / (40 * q37)) ≤ q23) (Tropic.Good q6 true true (Tropic.Op.sub q6 (Scale.R.val (q36 / 8) + Scale.R.val (dim p.V / (40 * q37))) q23)) (@Tropic.Op.leSub q6 _ q23) (@Iff.mp _ _
     (@RTrop.le _ _ _) (@gain' z qi1 m p d b))
   have q424 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 8, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 0⟩) q406 rfl
   have q425 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 8, 0⟩) (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) q395 rfl
   have q426 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 8, 0⟩) (⟨0, 1, 7⟩) (⟨1, 0, 0⟩) q404 rfl
   have q427 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 8, 0⟩) (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) q383 rfl
   have q428 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨8, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q429 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q426 q427 q428
   have q430 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 8, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q91 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q97
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q34 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨8, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
   have q431 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q425 q429 q430
   have q432 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 8, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q91 (nat_lit 1)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q97 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨8, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q23 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q170)
   have q433 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q431 q424 q432
   have q434 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q35 _ _ _ q422 q423) q433
   have q435 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q91 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q97 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have q436 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q34 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨8, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
   have q437 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q435 q436
   have q438 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q34 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨8, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q170)
   have q439 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q437 q438
   have q441 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
   have q442 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q443 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q441 q442
   have q444 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q170)
   have q445 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q443 q444
   have q447 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q448 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q170 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q449 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q447 q448 q125
   have q457 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 40, 0⟩) (⟨1, 0, 0⟩) (⟨0, 40, 0⟩) q177 rfl
   have q458 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q175 (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
   have q468 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q469 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q468 q367 q125
   have q471 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q472 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q367 q471
   have q474 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q10 q20)) (Tropic.Op.eqSub q6 q10 q20) (And.left (And.right (Ej_trigger 14)))
   have q475 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q476 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q477 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q475 q476
   have q478 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q10 q20) (Tropic.X.NF.atom q6 q10) (Tropic.X.NF.atom q6 q20) q477
   have q479 := Tropic.X.D.good _ _ q20 _ _ _ q478 (Tropic.Step.of_zero _ _ false q474)
   have q480 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q481 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q480 q476
   have q482 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q10 q12) (Tropic.X.NF.atom q6 q10) (Tropic.X.NF.atom q6 q12) q481
   have q483 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q10 q12)) (Tropic.Op.leSub q6 q10 q12) (@And.left _ _ (@Ej_trigger _))
   have q484 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q485 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q480 q484 q125
   have q486 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q20 _ _ _ q482 q483) q485
   have q487 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q488 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q20 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
   have q489 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q487 q484 q488
   have q490 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q491 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q480 q490
   have q499 := fun (q497 : Tropic.Good q6 false false q20) => @Iff.mp (0 < q20) (¬Tropic.Good q6 true true q20) (Tropic.Op.ltNot q6 q87 q20) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q20 true q497)
   have q500 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q14 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q49))) _ (@Tropic.Mag.scaleLB q6 _ q14 q20 _ (@Tropic.spot_intro q6 _ 11 q21 25 rfl rfl))
   have q504 := fun (q502 : Tropic.Good q6 false false q21) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q502)
   have q508 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 3
                                          (fun h => q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => Ej 10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 10)) (Tropic.fork q6 7 (fun h => Ej 14)
                                          fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Ej 50) fun h => q19) (Tropic.fork q6 11 (fun h => q21) fun h => q20)))) (Tropic.fork q6 19 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => q22) (Tropic.fork q6 14 (fun h => Scale.v compileScale) fun h => q23)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q24) fun h => q27) (Tropic.fork q6 18 (fun h => q29) fun h => q31))) (Tropic.fork q6 22
     (Tropic.fork q6 20 (fun h => q18) (Tropic.fork q6 21 (fun h => q32) fun h => q35)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q38) fun h => q39) (Tropic.fork q6 25 (fun h => Scale.v (EjS 6)) fun h => q41)))) }) 11 q21 25 rfl rfl
   have q511 := Tropic.spot_intro q6 ({ base := 25, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 3
                                          (fun h => q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => Ej 10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 10)) (Tropic.fork q6 7 (fun h => Ej 14)
                                          fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Ej 50) fun h => q19) (Tropic.fork q6 11 (fun h => q21) fun h => q20)))) (Tropic.fork q6 19 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => q22) (Tropic.fork q6 14 (fun h => Scale.v compileScale) fun h => q23)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q24) fun h => q27) (Tropic.fork q6 18 (fun h => q29) fun h => q31))) (Tropic.fork q6 22
     (Tropic.fork q6 20 (fun h => q18) (Tropic.fork q6 21 (fun h => q32) fun h => q35)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q38) fun h => q39) (Tropic.fork q6 25 (fun h => Scale.v (EjS 6)) fun h => q41)))) }) 12 q20 25 rfl rfl
   have q512 := @Iff.mp _ (¬Tropic.Cmp q6 q45 q20 q7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q513 := Tropic.checked q6 ({ base := 25, env := Tropic.fork q6 12 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5))) (Tropic.fork q6 3
                                       (fun h => q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => Ej 10))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 10)) (Tropic.fork q6 7 (fun h => Ej 14)
                                       fun h => Tropic.Step.cost q6 (Ej 14))) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Ej 50) fun h => q19) (Tropic.fork q6 11 (fun h => q21) fun h => q20)))) (Tropic.fork q6 19 (Tropic.fork q6 15
     (Tropic.fork q6 13 (fun h => q22) (Tropic.fork q6 14 (fun h => Scale.v compileScale) fun h => q23)) (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q24) fun h => q27) (Tropic.fork q6 18 (fun h => q29) fun h => q31))) (Tropic.fork q6 22
     (Tropic.fork q6 20 (fun h => q18) (Tropic.fork q6 21 (fun h => q32) fun h => q35)) (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => q38) fun h => q39) (Tropic.fork q6 25 (fun h => Scale.v (EjS 6)) fun h => q41)))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))))))) 25 rfl rfl
   have q515 := fun (q501 : Tropic.Cmp q6 q45 q21 q7) => have q505 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 11 q21 25 rfl rfl) _ _ q49 q501 q504 (Tropic.Mag.rootMark q6 q45) :); have q506 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q6 _ q45 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q49))) _ q505 :); have q507 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 11 q21 25 rfl rfl) _ q506 (@Tropic.checked q6 _ _ 25 rfl
     (@Eq.refl Bool true)) :); have q509 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q508 q507) _ (@Tropic.Mag.weak q6 _ q45 q45 q20 _ (@Tropic.spot_intro q6 _ 12 q20 25 rfl rfl) q21 _ q508 (@Tropic.Step.cost_lb q6 q20) q499
     (Tropic.Mag.rootMark q6 q45)) :); have q510 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q45 _ (@Tropic.Mag.ofOne q6 _ _ q49)) _ q509 :); have q514 := (Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ q511 q512 q9 _ q510 q513 :);
     (Tropic.Mag.finish _ _ q514 :)
   have q516 := Tropic.Mag.weak _ _ _ q45 _ _ q508 _ _ q511 (Tropic.Step.cost_ub _ _ q515) q504 (Tropic.Mag.twoMark q6 q14)
   have q520 := fun (q1 : ¬AlmostLE (Scale.v compileScale) q3 0) => have q103 := (fun (q102 : ¬Tropic.Cmp q6 (Scale.v compileScale) q7 q31) => q1 (@Iff.mpr _ _ (@Iff.refl _) q102) :); have q108 := (fun
     (q100 : ¬Tropic.Cmp q6 q45 q31 q101) => have q106 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q105 q100) (Tropic.X.NF.atom q6 q31) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q103) q9 q106 :) :); have q109 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q103) q9 :); have q139 := (fun (q137 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q31 q30)) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q109 (Tropic.Op.maxComp q6 q30 q87 q137) :); have q140 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q139) :); have q144 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.good _ _ q31 _ _ _ q136 q140) q143 :); have q156 := (fun (q99 : ¬Tropic.Promo q6 true q31 q29) => have q124 := (Tropic.X.D.lack q6 q31 true q29 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q26 (nat_lit 1) q110)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q25
     (nat_lit 1) q110))) q123 q99 :); have q149 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q124 q128) q144 q148 :); have q151 := (Tropic.X.D.doneNeg _ _ _ _ _ q149 (Tropic.X.NF.atom q6 q31) q150 :);
     have q152 := (Tropic.X.D.good _ _ q101 _ _ (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     (Tropic.X.NF.atom q6 q31) q151 :); have q153 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q152 q141) q105 q150 :); have q154 := (Tropic.Step.sign_zero _ q101 (Tropic.Op.maxY q6 q30 q87) q153 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q109 q154 :) :); have q203 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q156) :); have q205 := (fun (q202 : Tropic.Good q6 false false q27) =>
     have q204 := (Tropic.Step.prod_left q6 q27 q24 q29 (Tropic.Op.divRow q6 q27 q23) q202 :); (Tropic.Step.cmp_link _ q45 _ _ q203 q109 q204 :) :); have q216 := (Tropic.Mag.plus _ _ _ _ q215 _ (@Tropic.Mag.ofUnit q6 _ q192 _
     (@Tropic.Mag.ofMul q6 _ q27 _ (@Tropic.spot_intro q6 _ 17 q27 25 rfl rfl) q24 _ q213 q29 _ (@Tropic.spot_intro q6 _ 18 q29 25 rfl rfl) (Tropic.Op.divRow q6 q27 q23) (@Tropic.Step.cmp_link q6 q45 q31 q29 q203 q109))) :);
     have q217 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q192 _ (@Tropic.Mag.ofOne q6 _ _ q49)) _ q216 :); have q234 := (Tropic.Mag.weak _ _ _ _ _ _ q49 _ _ (@Tropic.spot_intro q6 _ 19 q31 25 rfl rfl)
     (Classical.byContradiction q103) q9 q233 :); have q262 := (fun (q191 : Tropic.Cmp q6 q45 q27 q41) => have q259 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q234 _ q258) _ (@Tropic.Mag.plus q6 _ q192 _
     (@Tropic.Mag.weak q6 _ q192 q45 q31 _ (@Tropic.spot_intro q6 _ 19 q31 25 rfl rfl) q29 _ (@Tropic.spot_intro q6 _ 18 q29 25 rfl rfl) q203 q109 (Tropic.Mag.twoMark q6 q192)) _ (@Tropic.Mag.weak q6 _ q192 q45 q27 _
     (@Tropic.spot_intro q6 _ 17 q27 25 rfl rfl) q41 _ (@Tropic.spot_intro q6 _ 26 q41 25 rfl rfl) q191 q205 (Tropic.Mag.twoMark q6 q192))) :); have q260 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q6 _ 26 q41 25 rfl rfl) _ _ q49 (@Iff.mp _ _ (@Iff.refl _) (@floor z qi1 m p d b)) (Tropic.Step.cmp_link _ _ _ _ q191 q205) _ (Tropic.Mag.plus _ _ _ _ q217 _ q259) (@Tropic.checked q6 _ _ 25 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q201 q260) :) :); have q263 := (Tropic.X.D.small q6 true q27 true q41 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q6) q41 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.X.NF.atom q6 q41) q262 :); have q292 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q263 q264) q284 q291 :);
     have q305 := (fun (q98 : ¬Tropic.Cmp q6 q45 q18 q96) => have q181 := (Tropic.X.D.small q6 false q18 false q96 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨40, 0, 0⟩) q175) q180 q98 :); have q183 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q181 q182) (Tropic.X.NF.atom q6 q18) :); have q184 := (Iff.mpr (Tropic.Step.inv_good q6 q18 q32 rfl false false) q183 :); have q185 := (Tropic.Step.prod_right _ q35 _ q38
     (Tropic.Op.divRow q6 q35 q18) q184 :); have q187 := (Tropic.X.D.good q6 true q27 true q38 q186 q174 (Tropic.Step.of_zero q6 q38 true q185) :); have q298 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q187 q190) q292 q297 :); have q303 := (Tropic.Step.prod_sign q6 q27 q24 q29 (Tropic.Op.divRow q6 q27 q23) true false (Tropic.X.D.doneNeg _ _ _ _ _ q298 q122 q299) (Classical.byContradiction q302) :);
     (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q156) q303 :) :); have q312 := (fun (q306 : Tropic.Good q6 false false q18) => have q307 := (Tropic.Step.prod_right _ q35 _ q38 (Tropic.Op.divRow q6 q35 q18) (@Iff.mpr _ _
     (Tropic.Step.inv_good q6 q18 q32 rfl false false) q306) :); have q308 := (Tropic.X.D.good q6 true q27 true q38 q186 q174 (Tropic.Step.of_zero q6 q38 true q307) :); have q309 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q308 q190) q292 q297 :); have q310 := (Tropic.Step.prod_sign q6 q27 q24 q29 (Tropic.Op.divRow q6 q27 q23) true false (Tropic.X.D.doneNeg _ _ _ _ _ q309 q122 q299) (Classical.byContradiction q302) :);
     (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q156) q310 :) :); have q314 := (fun (q94 : Tropic.Good q6 false false q97) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q305) q312 (@Iff.mp _ _
     (@Tropic.Step.inv_good q6 q96 q97 rfl _ _) q94) :); have q330 := (Tropic.Mag.weak _ _ _ _ _ _ q49 _ _ (@Tropic.spot_intro q6 _ 19 q31 25 rfl rfl) (Classical.byContradiction q103) q9 q329 :);
     have q333 := (Tropic.Mag.ofInv _ _ _ _ q331 _ _ q332 (@Eq.refl (Hy ℝ) q32) q312 :); have q334 := (Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q333) :); have q335 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q11 _
     (@Tropic.Mag.ofMul q6 _ q27 _ (@Tropic.spot_intro q6 _ 17 q27 25 rfl rfl) q24 _ q213 q29 _ (@Tropic.spot_intro q6 _ 18 q29 25 rfl rfl) (Tropic.Op.divRow q6 q27 q23) (@Tropic.Step.cmp_link q6 q45 q31 q29 q203 q109))) _
     (Tropic.Mag.plus _ _ _ _ q330 _ q334) :); have q340 := (fun (q336 : Tropic.Good q6 false false q38) => have q337 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.negate q6 _ q27 q186 _ (@Tropic.X.D.good q6 _ q27 _ q38 q186 q174
     (@Tropic.Step.of_zero q6 q38 _ q336)) q190) q292 q297 :); have q338 := (Tropic.Step.prod_sign q6 q27 q24 q29 (Tropic.Op.divRow q6 q27 q23) true false (Tropic.X.D.doneNeg _ _ _ _ _ q337 q122 q299) (Classical.byContradiction q302) :);
     (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q156) q338 :) :); have q341 := (Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q6 _ 22 q35 25 rfl rfl) _ _ q332 _ _ (@Tropic.spot_intro q6 _ 23 q38 25 rfl rfl)
     (Tropic.Op.divRow q6 q35 q18) q340 :); have q342 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q11 _ q341) _ (@Tropic.Mag.weak q6 _ q11 q45 q31 _ (@Tropic.spot_intro q6 _ 19 q31 25 rfl rfl) q29 _
     (@Tropic.spot_intro q6 _ 18 q29 25 rfl rfl) q203 q109 (Tropic.Mag.twoMark q6 q11)) :); have q347 := (fun (q343 : ¬Tropic.Cmp q6 q45 q27 q38) => have q344 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q6 _ q27 _ _ _
     (@Tropic.X.D.negate q6 _ q27 q186 _ (@Tropic.X.D.small q6 _ q27 _ q38 q186 q174 q343) q190) q292 q297) q122 q299 :); have q345 := (Tropic.Step.prod_sign q6 q27 q24 q29 (Tropic.Op.divRow q6 q27 q23) true false q344
     (Classical.byContradiction q302) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q156) q345 :) :); have q350 := (Tropic.Mag.weak _ _ _ _ _ _ q348 _ _ q349 (Classical.byContradiction q347) q205
     (Tropic.Mag.twoMark q6 q11) :); have q357 := (fun (q351 : Tropic.Good q6 false false q35) => have q352 := (Tropic.Step.prod_left q6 q35 q32 q38 (Tropic.Op.divRow q6 q35 q18) q351 :);
     have q353 := (Tropic.X.D.good q6 true q27 true q38 q186 q174 (Tropic.Step.of_zero q6 q38 true q352) :); have q354 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q353 q190) q292 q297 :);
     have q355 := (Tropic.Step.prod_sign q6 q27 q24 q29 (Tropic.Op.divRow q6 q27 q23) true false (Tropic.X.D.doneNeg _ _ _ _ _ q354 q122 q299) (Classical.byContradiction q302) :); (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q156) q355 :) :); have q381 := (fun (q325 : Tropic.Cmp q6 q45 q35 q23) => have q358 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 22 q35 25 rfl rfl) _ _ q212 q325 q357
     (Tropic.Mag.twoMark q6 q11) :); have q377 := (Tropic.Mag.plus _ _ _ _ q350 _ (Tropic.Mag.plus _ _ _ _ q358 _ q376) :); have q378 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q326 _ q335) _
     (Tropic.Mag.plus _ _ _ _ q342 _ q377) :); have q379 := (Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ q55 q54 q9 _ q378 (@Tropic.checked q6 _ _ 25 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q241 q379) :) :); have q382 := (Tropic.X.D.small q6 true q35 true q23 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q23 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.X.NF.atom q6 q23) q381 :); have q460 := (fun (q323 : ¬Tropic.Good q6 true true q96) => have q390 := (fun (q389 : ¬Tropic.Good q6 true false q96) => q323
     (Tropic.Step.sign_cover _ _ q389) :); have q391 := (Iff.mpr (Tropic.Step.inv_good q6 q96 q97 rfl true false) (Classical.byContradiction q390) :); have q392 := (Tropic.Step.prod_sign q6 q91 q97 q321
     (Tropic.Op.divRow q6 q91 q96) false false (Classical.byContradiction q317) q391 :); have q394 := (Tropic.X.D.good q6 true q35 false q321 q393 q388 q392 :); have q440 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q394 q396) q434 q439 :); have q446 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q382 q384) q440 q445 :); have q455 := (fun (q324 : Tropic.Good q6 true false q18) =>
     have q450 := (Tropic.Step.prod_sign q6 q35 q32 q38 (Tropic.Op.divRow q6 q35 q18) true false (Tropic.X.D.doneNeg _ _ _ _ _ q446 q173 q449) (@Iff.mpr _ _ (@Tropic.Step.inv_good q6 q18 q32 (@Eq.refl (Hy ℝ) q32) _ _) q324) :);
     have q451 := (Tropic.X.D.good q6 true q27 true q38 q186 q174 q450 :); have q452 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q451 q190) q292 q297 :); have q453 := (Tropic.Step.prod_sign q6 q27 q24 q29
     (Tropic.Op.divRow q6 q27 q23) true false (Tropic.X.D.doneNeg _ _ _ _ _ q452 q122 q299) (Classical.byContradiction q302) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q156) q453 :) :);
     have q456 := (Tropic.X.D.good q6 true q96 true q18 q179 (Tropic.X.NF.atom q6 q18) (Tropic.Step.sign_cover _ _ q455) :); have q459 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q456 q457) q180 q458 :);
     (q323 q459 :) :); have q461 := (Iff.mpr (Tropic.Step.inv_good q6 q96 q97 rfl true true) (Classical.byContradiction q460) :); have q462 := (Tropic.Step.prod_sign q6 q91 q97 q321 (Tropic.Op.divRow q6 q91 q96) false true
     (Classical.byContradiction q317) q461 :); have q464 := (fun (q89 : Tropic.Good q6 true false q32) => have q318 := (Tropic.X.D.good q6 true q96 false q18 q179 (Tropic.X.NF.atom q6 q18) (@Iff.mp _ _
     (@Tropic.Step.inv_good q6 q18 q32 rfl _ _) q89) :); have q319 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q318 q178) q180 :); have q320 := (Iff.mpr (Tropic.Step.inv_good q6 q96 q97 rfl true false) q319 :);
     have q322 := (Tropic.Step.prod_sign q6 q91 q97 q321 (Tropic.Op.divRow q6 q91 q96) false false (Classical.byContradiction q317) q320 :); (Tropic.Step.prod_nz q6 q91 q97 q321 (Tropic.Op.divRow q6 q91 q96) q93 q314
     (Tropic.Step.sign_zero _ _ q322 q462) :) :); have q465 := (Iff.mp (Tropic.Step.inv_good q6 q18 q32 rfl true true) (Tropic.Step.sign_cover _ _ q464) :); have q466 := (fun (q88 : Tropic.Promo q6 true q20 q18) =>
     Tropic.Step.promo_sign _ _ _ _ q88 q465 :); have q467 := (Tropic.X.D.lack q6 q20 true q18 q179 (Tropic.X.NF.atom q6 q18) q466 :); have q495 := (fun (q86 : ¬Tropic.Promo q6 true q20 q19) => have q470 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.lack _ _ _ _ _ q370 q86) q469 :); have q473 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q467 q372) q470 q472 :); have q492 := (Tropic.X.D.plus _ _ _ _ _ _ q473
     (Tropic.X.D.plus _ _ _ _ _ _ q479 q486 q489) q491 :); have q493 := (Tropic.X.D.doneNeg _ _ _ _ _ q492 (Tropic.X.NF.atom q6 q20) q475 :); (@Iff.mp (0 < q20) (¬Tropic.Good q6 true true q20) (Tropic.Op.ltNot q6 q87 q20) (@And.left _ _
     (@Q_large _)) q493 :) :); have q496 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q495) :); have q517 := (Tropic.Mag.plus _ _ _ _ q516 _ (@Tropic.Mag.weak q6 _ q14 q45 q20 _ q511 q19 _
     (@Tropic.spot_intro q6 _ 10 q19 25 rfl rfl) q496 q499 (Tropic.Mag.twoMark q6 q14)) :); have q518 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 10 q19 25 rfl rfl) _ _ q49 q85 (Tropic.Step.cmp_link _ q45 _ _ q496 q499) _
     (Tropic.Mag.plus _ _ _ _ q500 _ q517) (@Tropic.checked q6 _ _ 25 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q80 q518) :)
   exact Classical.byContradiction q520)

set_option maxHeartbeats 4000000 in
theorem tight_s : b.Tight (b.s.pow I) := by
  refine ⟨le_rfl,Sector.pow_mono b.le,?_⟩
  have e : b.slack (b.s.pow I) = z.G.res (hcard I) *
      ((d.pot b.tilt p.base b.n - d.pot b.tilt p.base b.s) / b.step) := by
    rw [slack,d.pot_pow,d.pot_pow, ←mul_sub,mul_div_assoc]
  unfold Crisp
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   have q2 := Input.instLightGMarks z
   let q3 := Scale.R.val (slack b (Sector.pow b.s I))
   have q4 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 14 rfl)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Ej 6
   let q8 := Ej 14
   let q9 := Tropic.Step.one q6
   have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q9) (@Iff.refl _) q4
   have q11 := Tropic.Step.cmp_link q6 (Scale.v payScale) q8 q9 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
   have q12 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   let q13 := Ej 0
   let q14 := Ej 5
   have q15 := @Iff.mp _ (¬Tropic.Cmp q6 q13 q14 q9) (@Iff.refl _) q12
   let q16 := pot d b.tilt (base p) b.n - pot d b.tilt (base p) b.s
   let q17 := q16 / step b
   let q18 := Scale.R.val q17
   let q19 := q18 - 0
   let q20 := max q19 0
   let q21 : (Hy ℝ) := hnatCast (hcard I)
   let q22 := Tropic.Op.mul q6 q20 q21
   let q23 := 0 - q3
   let q24 := max q23 0
   let q25 := Tropic.Op.sub q6 q24 q23
   let q26 := Tropic.Step.cost q6 q7
   let q27 := Scale.R.val (Scale.res z.G q21)
   let q28 := q21 - q27
   let q29 := Scale.R.val (step b)
   let q30 := Scale.R.val q16 / q29
   let q31 := Tropic.Op.mul q6 q30 q28
   let q32 := Scale.v compileScale
   let q33 := Tropic.Step.cost q6 q32
   let q34 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q14) (Tropic.fork q6 2 (fun h => q20) fun h => q3)) (Tropic.fork q6 5 (Tropic.fork q6 4
                                      (fun h => q21) fun h => q22) (Tropic.fork q6 6 (fun h => q25) (Tropic.fork q6 7 (fun h => q24) fun h => Tropic.Step.cost q6 q14)))) (Tropic.fork q6 13 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q7)
     fun h => q26) (Tropic.fork q6 11 (fun h => q8) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 q8) fun h => Ej 50))) (Tropic.fork q6 15 (Tropic.fork q6 14 (fun h => q28) fun h => q30) (Tropic.fork q6 16 (fun h => q31)
     (Tropic.fork q6 17 (fun h => q33) fun h => q32)))) }
   let q35 := Tropic.Mag.join q6 q13 q32
   have q36 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q35)
   have q37 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q34 1 q14 15 rfl rfl) _ _ (Tropic.spot_intro q6 q34 0 q9 15 rfl rfl) (And.right (EjS_cmp 5)) (Tropic.Step.cmp_z _ _ _ _ q15) q36
   have q38 := Tropic.checked q6 q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
   have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q34 0 q9 15 rfl rfl) _ _ (Tropic.spot_intro q6 q34 1 q14 15 rfl rfl) q15 q11 _ q37 q38
   let q42 := Tropic.Step.two q6
   let q51 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q52 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q51
   let q54 := Tropic.Step.zero q6
   let q55 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   have q56 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q57 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q55
   let q58 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q55
   have q59 := Tropic.X.NF.sub q6 q54 q3 q23 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q57 q58 (Tropic.Op.subRow q6 q54 q3) (@Eq.refl (Hy ℝ) q54) (Tropic.X.NF.atom q6 q3) q56
   have q60 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q61 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q52
   have q62 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q6) q57 q52 q58 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q52 q60 q61
   have q63 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q24 q23) (Tropic.X.NF.atom q6 q24) q59 q62
   have q64 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q65 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
   let q66 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q51
   have q67 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q57 q52 q58 q66 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q60 q64 q65
   have q69 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q58
   have q70 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q6) q58 q66 q52 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q58 q64 q69
   let q71 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q58 q66
   have q78 := Iff.mp (@RTrop.lt z.G 0 (step b)) (@And.left _ _ (@step_size z qi1 m p d b))
   let q79 := Tropic.Op.inv q6 q29
   have q83 := fun (q77 : Tropic.Good q6 false false q29) => have q80 := (Iff.mpr (Tropic.Step.inv_good q6 q29 q79 rfl false false) q77 :); have q81 := (Iff.mp (Tropic.Step.inv_good q6 q29 q79 rfl true true)
     (Tropic.Step.of_zero _ _ true q80) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q29) (¬Tropic.Good q6 true true q29) (Tropic.Op.ltNot q6 q54 q29) q78 q81 :)
   have q86 := fun (q84 : ¬Tropic.Good q6 true false q79) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q29) (¬Tropic.Good q6 true true q29) (Tropic.Op.ltNot q6 q54 q29) q78 (@Iff.mp _ _
     (Tropic.Step.inv_good q6 q29 q79 rfl true true) (@Tropic.Step.sign_cover q6 q79 q84))
   have q87 := Iff.mp (Tropic.Step.inv_good q6 q29 q79 rfl true false) (Classical.byContradiction q86)
   have q88 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl (Hy ℝ) (Tropic.Op.mul q6 q25 q29)) false _ (Tropic.Op.maxX q6 q23 q54) q87
   have q89 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q52
   have q90 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) _ (Tropic.Op.subRow q6 q24 q54) (Tropic.X.NF.atom q6 q24) rfl q89
   have q93 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q96 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q79 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   have q97 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q96
   let q98 := Scale.R.val (pot d b.tilt (base p) b.s)
   have q99 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q98 _ _ _ 1 q97
   have q100 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q99 (@Eq.refl Bool true)
   let q101 := Scale.R.val (pot d b.tilt (base p) b.n)
   have q102 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q101 _ _ _ 1 q97
   have q103 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q102 rfl
   let q104 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q98 (nat_lit 1) q96
   let q105 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q104
   let q106 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q101 (nat_lit 1) q96
   let q107 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q106
   have q108 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q105 q107
   have q109 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q100 q103 q108
   let q110 := q101 - q98
   have q111 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q98 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q112 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q101 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q113 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q111 q112
   have q114 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q101 q98) (Tropic.X.NF.atom q6 q101) (Tropic.X.NF.atom q6 q98) q113
   have q115 := Tropic.X.NF.mul _ q110 _ q30 _ _ _ (Tropic.Op.divRow q6 q110 q29) q114 (Tropic.X.NF.atom q6 q79) q109
   have q116 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q106
   have q117 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q27 _ _ _ 1 q116
   have q118 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q117 rfl
   have q119 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q104
   have q120 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q27 _ _ _ 1 q119
   have q121 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q120 rfl
   let q122 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27 (nat_lit 1) q106
   let q123 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q122
   let q124 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27 (nat_lit 1) q104
   let q125 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q124
   have q126 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q123 q125
   have q127 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q118 q121 q126
   let q128 := q27 * q18
   let q129 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q130 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q107 q105
   let q131 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q125 q123
   have q132 := Tropic.X.NF.mul q6 q27 q30 q128 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q129) q130 q131 rfl (Tropic.X.NF.atom q6 q27) q115 q127
   have q133 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q57
   have q134 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q124 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q135 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q122 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q136 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q134 q135 q65
   have q137 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q136 q133
   have q138 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q3 q128) (Tropic.X.NF.atom q6 q3) q132 q137
   have q139 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q3 q128) (@Iff.mp _ _ (@RTrop.eq _ _ _) e))
   have q140 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q60 q136 q65
   have q141 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q25 _ _ _ q138 q139) q140
   have q142 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q66 q123
   let q143 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q123 q66
   have q144 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q125 q143
   have q145 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q142 q144
   let q146 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q125 q143
   have q147 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q58 q146
   have q148 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q145 q147
   have q150 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q6) q106
   have q151 := @Cash.Proof.preR _ (Tropic.X.NF.setup q6) q27 _ _ _ 1 q150
   have q152 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q151 rfl
   have q153 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q6) q104
   have q154 := @Cash.Proof.preR _ (Tropic.X.NF.setup q6) q27 _ _ _ 1 q153
   have q155 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q154 rfl
   let q156 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q122
   let q157 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q124
   have q158 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q156 q157
   have q159 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q152 q155 q158
   let q160 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   have q161 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q160
   have q162 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q79 _ _ _ 1 q161
   have q163 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q101 _ _ _ 1 q162
   have q164 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q163 (@Eq.refl Bool true)
   have q165 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q98 _ _ _ 1 q162
   have q166 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q165 (@Eq.refl Bool true)
   let q167 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q79 (nat_lit 1) q160
   let q168 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q101 (nat_lit 1) q167
   let q169 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q168
   let q170 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q98 (nat_lit 1) q167
   let q171 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q170
   have q172 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q169 q171
   have q173 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q164 q166 q172
   let q174 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q157 q156
   let q175 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q169 q171
   have q176 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q174 q175
   have q177 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q159 q173 q176
   have q178 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q129 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q179 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q160
   have q180 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q179
   have q181 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q178 q180
   have q182 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q21 q27) (Tropic.X.NF.atom q6 q21) (Tropic.X.NF.atom q6 q27) q181
   have q183 := Tropic.X.NF.mul _ q30 q28 q31 _ _ _ (@Eq.refl (Hy ℝ) q31) q115 q182 q177
   have q185 := Tropic.spot_intro q6 q34 8 (Tropic.Step.cost q6 q14) 15 rfl rfl
   let q186 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q13 q14) q7) q8) (Scale.v z.G)
   have q187 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q186)
   have q188 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q187)
   have q189 := Tropic.Mag.marked q6 q34 q186 q14 (Tropic.Pack.spot (Nat.pow 15 8)) q185 (Tropic.Mag.rightMark _ _ _ _ q188)
   have q190 := Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q6 q34 1 q14 15 rfl rfl) _ _ q185 (Tropic.Step.cost_lb q6 q14) (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Mag.twoMark q6 q186)
   have q191 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q34 _ _ (@Tropic.Mag.ofOne q6 q34 _ (Tropic.spot_intro q6 q34 0 q9 15 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q189 _ q190)
   have q192 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q34 0 q9 15 rfl rfl) _ _ (Tropic.spot_intro q6 q34 1 q14 15 rfl rfl) q15 q11 _ q191 (@Tropic.checked q6 q34 _ 15 rfl (@Eq.refl Bool true))
   have q193 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q34 0 q9 15 rfl rfl)
   have q194 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q34 10 q26 15 rfl rfl) (@Tropic.Mag.rightMark q6 q186 _ q7 (Tropic.Mag.leftMark _ _ _ _ q187))
   have q195 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 6 rfl)
   have q196 := @Iff.mp _ (¬Tropic.Cmp q6 q14 q7 q9) (@Iff.refl _) q195
   have q197 := Tropic.Mag.weak q6 q34 q186 q42 q7 (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.spot_intro q6 q34 9 q7 15 rfl rfl) q26 (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.spot_intro q6 q34 10 q26 15 rfl rfl) (Tropic.Step.cost_lb q6 q7)
     (Tropic.Step.cmp_z _ _ _ _ q196) (Tropic.Mag.twoMark q6 q186)
   have q198 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q186 _ q193) _ (Tropic.Mag.plus _ _ _ _ q194 _ q197)
   have q199 := Tropic.checked q6 q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))))) 15 rfl rfl
   have q200 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q34 0 q9 15 rfl rfl) _ _ (Tropic.spot_intro q6 q34 9 q7 15 rfl rfl) q196 q11 _ q198 q199
   have q201 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q186 _ q193) _ (@Tropic.Mag.plus q6 q34 q186 _ (@Tropic.Mag.marked q6 q34 q186 q8 _ (@Tropic.spot_intro q6 q34 12 _ 15 rfl rfl) (@Tropic.Mag.rightMark q6 q186 _ q8 q187)) _
     (@Tropic.Mag.weak q6 q34 q186 q42 q8 _ (Tropic.spot_intro q6 q34 11 q8 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q34 12 _ 15 rfl rfl) (@Tropic.Step.cost_lb q6 q8) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.twoMark q6 q186)))
   have q202 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q34 0 q9 15 rfl rfl) _ _ (Tropic.spot_intro q6 q34 11 q8 15 rfl rfl) q10 q11 _ q201 (@Tropic.checked q6 q34 _ 15 rfl (@Eq.refl Bool true))
   have q203 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q192 q200) q202
   have q204 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 50 rfl)
   have q205 := @Iff.mp _ (¬Tropic.Cmp q6 q8 (Ej 50) q9) (@Iff.refl _) q204
   have q206 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q34 13 (Ej 50) 15 rfl rfl) _ _ (Tropic.spot_intro q6 q34 0 q9 15 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q205) (@Tropic.Mag.rightMark q6 q186 _ _
     (Tropic.Mag.rootMark q6 q186))
   have q207 := Tropic.checked q6 q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 13))))) 15 rfl rfl
   have q208 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q34 0 q9 15 rfl rfl) _ _ (Tropic.spot_intro q6 q34 13 (Ej 50) 15 rfl rfl) q205 q11 _ q206 q207
   have q210 := Tropic.Mag.ofUnit _ _ q186 _ (Tropic.Mag.negUnit _ _ _ q193)
   have q212 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q193)
   have q215 := fun (q213 : Tropic.Good q6 false false q33) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q213)
   have q220 := fun (q211 : Tropic.Cmp q6 q42 q33 q9) => have q216 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q34 17 q33 15 rfl rfl) _ _ (Tropic.spot_intro q6 q34 0 q9 15 rfl rfl) q211 q215 (Tropic.Mag.twoMark q6 q13) :);
     have q217 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q34 17 q33 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q212 _ q216) (@Tropic.checked q6 q34 _ 15 rfl (@Eq.refl Bool true)) :); have q218 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q34 1 q14 15 rfl rfl) _ _ (Tropic.spot_intro q6 q34 0 q9 15 rfl rfl) (And.right (EjS_cmp 5)) (Tropic.Step.cmp_z _ _ _ _ q15) q217 :); have q219 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q34 0 q9 15 rfl rfl) _ _ (Tropic.spot_intro q6 q34 1 q14 15 rfl rfl) q15 q11 _ q218 q38 :); (Tropic.Mag.finish _ _ q219 :)
   have q221 := Tropic.Mag.weak q6 q34 q186 q42 q33 (Tropic.Pack.spot (Nat.pow 15 17)) (Tropic.spot_intro q6 q34 17 q33 15 rfl rfl) q32 (Tropic.Pack.spot (Nat.pow 15 18)) (Tropic.spot_intro q6 q34 18 q32 15 rfl rfl)
     (Tropic.Step.cost_ub _ _ q220) q215 (Tropic.Mag.twoMark q6 q186)
   have q222 := Tropic.Step.cmp_link _ q42 _ _ (Tropic.Step.cost_ub _ _ q220) q215
   have q223 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q34 18 q32 15 rfl rfl) _ _ (Tropic.spot_intro q6 q34 0 q9 15 rfl rfl) (@And.left _ _ (EjS_cmp 5)) q222 (Tropic.Mag.rightMark _ _ _ _ q188)
   have q224 := Tropic.Mag.plus _ _ _ _ q210 _ (Tropic.Mag.plus _ _ _ _ q221 _ q223)
   have q225 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q34 17 q33 15 rfl rfl) _ q224 (@Tropic.checked q6 q34 _ 15 rfl (@Eq.refl Bool true))
   have q229 := fun (q209 : ¬Tropic.Cmp q6 (Scale.v z.G) q21 q9) => have q226 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q34 4 q21 15 rfl rfl) _ _ (Tropic.spot_intro q6 q34 0 q9 15 rfl rfl) (@Scale.small_mod _ _ qi3)
     (Tropic.Step.cmp_z _ _ _ _ q209) q225 :); have q227 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q34 0 q9 15 rfl rfl) _ _ (Tropic.spot_intro q6 q34 4 q21 15 rfl rfl) q209 q11 _ q226 (@Tropic.checked q6 q34 _ 15 rfl
     (@Eq.refl Bool true)) :); have q228 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q203 q208) q227 :); (Tropic.Mag.finish _ _ q228 :)
   have q230 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q21) (Classical.byContradiction q229)
   have q231 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.G) q9 q28) (@Iff.refl _) q230
   have q235 := Tropic.X.G.upper q6 (XRTrop.residue z.G) q30 (XRTrop.val z.G q17) (@Eq.refl Bool true)
   have q239 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q124 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q240 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q122 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q241 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q239 q240 q65
   have q243 := Tropic.X.D.good _ false q3 true _ _ q138 (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q3 q128) (@Iff.mp _ _ (@RTrop.eq _ _ _) e))
   have q244 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q136 q69
   have q251 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q186)
   have q253 := XRTrop.up z.G q54 (Tropic.X.G.zero q6 XRTrop.arch)
   have q254 := Tropic.X.G.sub _ _ _ _ q23 q253 (XRTrop.val z.G (slack b (Sector.pow b.s I))) (Tropic.Op.subRow q6 q54 q3)
   have q255 := Tropic.X.G.sub _ _ q24 _ _ (Tropic.X.G.hi _ _ _ _ q254 q253) q254 (Tropic.Op.subRow q6 q24 q23)
   have q256 := Tropic.spot_intro q6 q34 0 q9 15 rfl rfl
   have q257 := Tropic.spot_intro q6 q34 6 q25 15 rfl rfl
   have q266 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q130
   have q267 := Tropic.X.NF.sub q6 q30 q54 q19 q130 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q130 (Tropic.Op.subRow q6 q30 q54) q115 (@Eq.refl (Hy ℝ) q54) q266
   have q268 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q106 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q269 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q270 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q268 q269 q65
   have q271 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q272 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q270 q271
   have q273 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q20 q19) (Tropic.X.NF.atom q6 q20) q267 q272
   have q274 := @Eq.refl (Hy ℝ) (Tropic.Op.mul q6 (Tropic.Op.sub q6 q20 q19) q21)
   have q275 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q20 _ _ _ 1 q161
   have q276 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q275 rfl
   have q277 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q163 rfl
   have q278 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q165 rfl
   let q279 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q168
   let q280 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q170
   have q281 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q279 q280
   have q282 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q277 q278 q281
   let q283 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q20 (nat_lit 1) q160
   let q284 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q283
   let q285 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q279 q280
   have q286 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q284 q285
   have q287 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ q276 q282 q286
   have q288 := Tropic.X.NF.mul _ _ _ _ _ _ _ q274 q273 (Tropic.X.NF.atom q6 q21) q287
   have q289 := Tropic.Step.prod_sign _ _ _ _ q274 false false (Tropic.Op.maxX q6 q19 q54) (trop_hnatCast (hcard I))
   have q291 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q283 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q293 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q285
   have q294 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q6) q285 q284 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q283) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q285 q291 q293
   have q296 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q168 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q297 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q170 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q298 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q169 q171 q279 q280 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q296 q297 q65
   have q299 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q174
   have q300 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q6) q175 q174 q285 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q174 q298 q299
   have q302 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q66
   have q303 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q6) q123 q66 q156 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q66 q240 q302
   have q304 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q125 q143 q157 q156 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q66 q66 q239 q303 q302
   have q305 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q58 q66
   have q306 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q6) q58 q146 q174 q66 q71 q304 q305
   have q307 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q56 q93 q65
   have q313 := Tropic.Mag.ofUnit _ _ q35 _ (Tropic.Mag.negUnit _ _ _ q193)
   have q329 := fun (q1 : ¬Scale.Tiny compileScale q3) => have q45 := (fun (q44 : ¬Tropic.Cmp q6 q32 q9 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q44) :); have q47 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q11 :);
     have q50 := (fun (q46 : Tropic.Cmp q6 q42 q3 q24) => have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q34 7 q24 15 rfl rfl) _ _ (Tropic.spot_intro q6 q34 0 q9 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@nn z qi1 m p I qi2 d b qi3 _)) (Tropic.Step.cmp_link _ _ _ _ q46 q47) _ (@Tropic.Mag.plus q6 q34 q35 _ (@Tropic.Mag.weak q6 q34 q35 q32 q9 _ (Tropic.spot_intro q6 q34 0 q9 15 rfl rfl) q3 _ (@Tropic.spot_intro q6 q34 3 q3 15 rfl rfl)
     (Classical.byContradiction q45) q11 q36) _ (@Tropic.Mag.weak q6 q34 q35 q42 q3 _ (@Tropic.spot_intro q6 q34 3 q3 15 rfl rfl) q24 _ (Tropic.spot_intro q6 q34 7 q24 15 rfl rfl) q46 q47 (@Tropic.Mag.twoMark q6 q35)))
     (@Tropic.checked q6 q34 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q48) :) :); have q53 := (Tropic.X.D.small q6 false q3 false q24 q52 (Tropic.X.NF.atom q6 q24) q50 :); have q75 := (fun
     (q43 : ¬Tropic.Cmp q6 q42 q3 q25) => have q68 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q63 q43) q67 :); have q72 := (Tropic.X.D.plus q6 false q3 q52 q71 q58 q53 q68 q70 :);
     have q73 := (Tropic.X.D.doneNeg _ _ _ _ _ q72 (Tropic.X.NF.atom q6 q3) q56 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q11 q73 :) :); have q76 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q75) q47 :); have q91 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 q24 q54) true (Tropic.Op.maxComp q6 q23 q54 q76) :); have q92 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q24 _ _ _ q90 q91) q64 :);
     have q94 := (Tropic.X.D.doneNeg q6 true q24 q66 q52 q92 (Tropic.X.NF.atom q6 q24) q93 :); have q95 := (Tropic.X.D.good _ _ q25 _ _ q52 (Tropic.X.NF.atom q6 q24) q94 :); have q149 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q95 q64) q141 q148 :); have q248 := (fun (q237 : ¬Tropic.Cmp q6 q42 q3 q128) => have q238 := (Tropic.X.D.small q6 false q3 true q128 q131 q132 q237 :);
     have q242 := (Tropic.X.D.negate q6 false q3 q131 q174 q238 q241 :); have q245 := (Tropic.X.D.plus q6 false q3 q174 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q58 q131) q58 q242 (Tropic.X.D.negate _ _ _ _ _ q243 q140) q244 :);
     have q246 := (Tropic.X.D.doneNeg _ _ _ _ _ q245 (Tropic.X.NF.atom q6 q3) q56 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q11 q246 :) :); have q250 := (fun (q236 : Tropic.Good q6 false false q30) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q248) q47 (Tropic.Step.prod_right q6 q27 q30 q128 rfl q236) :); have q252 := (Tropic.Mag.weak q6 q34 q186 (Scale.v z.G) q30 (Tropic.Pack.spot (Nat.pow 15 15))
     (Tropic.spot_intro q6 q34 15 q30 15 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q6 q34 0 q9 15 rfl rfl) q235 q250 q251 :); have q258 := (Tropic.X.G.lower _ _ _ q255 rfl q76 :);
     have q259 := (Tropic.Mag.weak q6 q34 q186 (Scale.v z.G) q9 (Tropic.Pack.spot (Nat.pow 15 0)) q256 q25 (Tropic.Pack.spot (Nat.pow 15 6)) q257 q258 q11 q251 :); have q265 := (fun (q184 : Tropic.Promo q6 false q25 q31) =>
     have q234 := (fun (q232 : Tropic.Good q6 false false q28) => Tropic.Step.cmp_link _ q42 _ _ (Tropic.Step.promo_cmp _ _ _ _ q184) q76 (Tropic.Step.prod_right q6 q30 q28 q31 rfl q232) :);
     have q260 := (Tropic.Mag.weak _ _ _ q42 _ _ q257 _ _ (Tropic.spot_intro q6 q34 16 q31 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q184) q76 (Tropic.Mag.twoMark q6 q186) :); have q261 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q6 q34 q186 _ (@Tropic.Mag.ofMul q6 q34 q30 _ (Tropic.spot_intro q6 q34 15 q30 15 rfl rfl) q28 _ (Tropic.spot_intro q6 q34 14 q28 15 rfl rfl) q31 _ (@Tropic.spot_intro q6 q34 16 q31 15 (@Eq.refl (Hy ℝ) q31) rfl)
     (@Eq.refl (Hy ℝ) q31) (@Tropic.Step.cmp_link q6 q42 q25 q31 (Tropic.Step.promo_cmp _ _ _ _ q184) q76))) _ q260 :); have q262 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q210 _ q252) _ (Tropic.Mag.plus _ _ _ _ q259 _ q261) :);
     have q263 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q34 14 q28 15 rfl rfl) _ _ (Tropic.spot_intro q6 q34 0 q9 15 rfl rfl) q231 q234 _ q262 (@Tropic.checked q6 q34 _ 15 rfl (@Eq.refl Bool true)) :);
     have q264 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q203 q208) q263 :); (Tropic.Mag.finish _ _ q264 :) :); have q310 := (fun (q41 : ¬Tropic.Cmp q6 q42 q25 q22) => have q290 := (Tropic.X.D.small _ true _ true _ _
     (@Tropic.X.NF.mul q6 q20 q21 q22 _ q179 q284 rfl (Tropic.X.NF.atom q6 q20) (Tropic.X.NF.atom q6 q21) q276) q41 :); have q292 := (Tropic.X.D.negate q6 true q25 q284 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6)
     (⟨0, 1, 0⟩) q283) q290 q291 :); have q295 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q25 false _ _ q288 q289) q292 q294 :); have q301 := (Tropic.X.D.plus q6 true q25 (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q6) q175 q174) q285 q174 (Tropic.X.D.lack _ _ _ _ _ q183 q265) q295 q300 :); have q308 := (Tropic.X.D.doneNeg q6 true q25 q71 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q57 q52)
     (Tropic.X.D.plus _ _ _ _ _ _ q149 q301 q306) q63 q307 :); have q309 := (Tropic.Step.sign_zero _ _ q88 (Tropic.Step.prod_sign _ _ _ _ rfl _ _ q308 q87) :); (Tropic.Step.prod_nz _ _ _ _ rfl q76 q83 q309 :) :); have q312 := (fun
     (q40 : Tropic.Good q6 false false q20) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q310) q76 (Tropic.Step.prod_left q6 q20 q21 q22 rfl q40) :); have q314 := (Tropic.Mag.weak _ _ _ _ _ _ q256 _ _
     (Tropic.spot_intro q6 q34 3 q3 15 rfl rfl) (Classical.byContradiction q45) q11 q36 :); have q317 := (fun (q315 : Tropic.Good q6 false false q21) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q310) q76
     (Tropic.Step.prod_right q6 q20 q21 q22 rfl q315) :); have q318 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q34 4 q21 15 rfl rfl) _ _ q256 (@Scale.small_mod _ _ qi3) q317 q36 :); have q319 := (Tropic.Mag.plus _ _ _ _ q313 _
     (Tropic.Mag.plus _ _ _ _ q314 _ q318) :); have q320 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q310) q76 :); have q321 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q34 2 q20 15 rfl rfl) _ _
     (Tropic.spot_intro q6 q34 4 q21 15 rfl rfl) _ _ (Tropic.spot_intro q6 q34 5 q22 15 rfl rfl) (@Eq.refl (Hy ℝ) q22) q320 :); have q322 := (Tropic.Mag.ofUnit q6 q34 q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
     (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) q321 :); have q323 := (Tropic.Mag.weak q6 q34 q35 q42 q3 (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q6 q34 3 q3 15 rfl rfl) q25
     (Tropic.Pack.spot (Nat.pow 15 6)) q257 (Classical.byContradiction q75) q47 (Tropic.Mag.twoMark q6 q35) :); have q324 := (Tropic.Mag.weak _ _ _ _ _ _ q257 _ _ (Tropic.spot_intro q6 q34 5 q22 15 rfl rfl)
     (Classical.byContradiction q310) q76 (Tropic.Mag.twoMark q6 q35) :); have q325 := (Tropic.Mag.plus q6 q34 q35 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) q323
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) q324 :); have q326 := (Tropic.Mag.plus _ _ _ _ q319 _ (Tropic.Mag.plus _ _ _ _ q322 _ q325) :);
     have q327 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q34 2 q20 15 rfl rfl) _ _ (Tropic.spot_intro q6 q34 0 q9 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@small_slack z qi1 m p d b)) q312 _ q326
     (@Tropic.checked q6 q34 _ 15 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q327) :)
   exact Classical.byContradiction q329)

/-- Crisp pair competitive with any pair. -/
theorem Crisp.compete {b : d.Band} {x : (p.V.pow I).Sector} (h : b.Crisp x)
    (y : (p.V.pow I).Sector) :
    (b.level y + b.rival y).val ≤ₐ[compileScale.v] (b.level x + b.rival x).val := by
  unfold Crisp at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := Scale.v compileScale
   let q3 := level b y
   let q4 := rival b y
   let q5 := Scale.R.val (q3 + q4)
   let q6 := level b x
   let q7 := rival b x
   let q8 := Scale.R.val (q6 + q7)
   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
   let q12 := Tropic.Step.two q11
   let q13 := q5 - q8
   let q14 := max q13 0
   let q15 := Scale.R.val (slack b y)
   let q16 := 0 - q15
   let q17 := max q16 0
   let q19 := Tropic.Step.zero q11
   let q20 := Tropic.Op.sub q11 q14 q19
   let q22 := Tropic.Step.one q11
   have q24 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q25 := @Iff.mp _ (¬Tropic.Cmp q11 (Ej 0) (Ej 5) q22) (@Iff.refl _) q24
   have q26 := Tropic.Step.cmp_link q11 q2 (Ej 5) q22 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q25)
   let q27 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q28 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q27
   have q29 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q28
   have q30 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) _ (Tropic.Op.subRow q11 q14 q19) (Tropic.X.NF.atom q11 q14) (@Eq.refl (Hy ℝ) q19) q29
   let q35 := Scale.R.val q3 + Scale.R.val q4
   let q36 := Scale.R.val q6 + Scale.R.val q7
   let q37 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q3) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q38 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q37
   let q39 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q4) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q40 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q39
   let q41 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q38 q40
   have q42 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q38 q40
   have q43 := Tropic.X.NF.add q11 (Scale.R.val q3) (Scale.R.val q4) q35 q38 q40 q41 (@Eq.refl (Hy ℝ) q35) (Tropic.X.NF.atom q11 (Scale.R.val q3)) (Tropic.X.NF.atom q11 (Scale.R.val q4)) q42
   let q44 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q6) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q45 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q44
   let q46 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q7) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q47 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q46
   have q48 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q45 q47
   let q49 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q45 q47
   have q50 := Tropic.X.NF.add q11 (Scale.R.val q6) (Scale.R.val q7) q36 q45 q47 q49 (@Eq.refl (Hy ℝ) q36) (Tropic.X.NF.atom q11 (Scale.R.val q6)) (Tropic.X.NF.atom q11 (Scale.R.val q7)) q48
   have q51 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q52 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q38
   have q53 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q51 q52
   have q54 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q55 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q40
   have q56 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q54 q55
   have q57 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q53 q56 q42
   let q58 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q44
   let q59 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q46
   have q60 := Tropic.X.NF.sub q11 q35 q36 q13 q41 q49 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q38 q58) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q59 q40))
     (Tropic.Op.subRow q11 q35 q36) q43 q50 q57
   have q61 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q28
   have q62 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q63 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q64 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11))
   have q65 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q62 q63 q64
   have q66 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q67 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q68 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q66 q67 q64
   have q69 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q68 q29
   have q70 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q65 q69 q61
   have q71 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q14 q13) (Tropic.X.NF.atom q11 q14) q60 q70
   have q76 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q77 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q39
   let q78 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q27
   have q79 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) q28 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q47 q77) q78 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q59 q40) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q76 q68 q64
   have q80 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q65 q79 q64
   have q82 := Input.instLightGMarks z
   let q83 := slack b (Sector.pow b.s I)
   let q84 := Scale.R.val q83
   let q85 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q84 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q86 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q85
   have q87 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q86
   have q88 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q62 q87
   have q89 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q86
   have q90 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q88 q67 q89
   let q91 := q84 - q5
   let q92 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q37
   have q93 := Tropic.X.NF.sub q11 q84 q35 q91 q86 q41 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q92 q86) q77) (Tropic.Op.subRow q11 q84 q35) (Tropic.X.NF.atom q11 q84) q43 q90
   have q94 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q95 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q96 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) q38 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q85) q92 q86 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q94 q95 q64
   have q97 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q98 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q99 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q98
   have q100 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q99
   have q101 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q97 q100
   have q102 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q99
   have q103 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q96 q101 q102
   have q104 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q15 q91) (Tropic.X.NF.atom q11 q15) q93 q103
   have q105 := @Iff.mp (q15 = Scale.R.val (q83 - (q3 + q4))) (Tropic.Good q11 false false (Tropic.Op.sub q11 q15 q91)) (Tropic.Op.eqSub q11 q15 q91) (@Iff.mp _ _ (@RTrop.eq _ _ _) (@conservation z qi1 m p I qi2 d b y))
   have q106 := Tropic.X.D.good _ _ q14 _ _ _ q104 (Tropic.Step.of_zero _ _ true q105)
   have q107 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q108 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q107 q97 q64
   have q109 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q96 q108 q64
   let q110 := Scale.R.val (slack b x)
   let q113 : (Tropic.Basis q11) := { base := 7, env := Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q17) fun h => q22) (Tropic.fork q11 2 (fun h => q14) fun h => q110) }
   have q114 := @Iff.mp _ (¬Tropic.Cmp q11 q2 q22 q110) (@Iff.refl _) h
   have q117 := Tropic.checked q11 q113 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   let q120 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q110 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q121 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q120
   have q123 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q120 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q124 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q120
   have q125 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q86 q124
   let q126 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q86 q124
   have q127 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q92 q126
   have q128 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q125 q127
   let q129 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q98
   have q130 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q92 q126) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q129 q77)
   have q131 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q128 q130
   have q133 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) q58 q86
   let q134 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q86 q58
   have q135 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q134 q124
   have q136 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q133 q135
   let q137 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q134 q124
   have q138 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q137
   have q139 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q94 q136 q138
   have q140 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q78 q129
   have q141 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q59
   have q142 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q97 q141
   let q143 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q78 q129
   have q144 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q143 q59
   have q145 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q140 q142 q144
   have q146 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q137 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q143 q59)
   have q147 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q139 q145 q146
   let q148 := q84 - q8
   have q149 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q51 q89
   have q150 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) q134 q59 q45 q47 q86 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q86 q149 q54 q89
   have q151 := @Tropic.X.NF.sub.{0} q11 q84 q36 q148 q86 q49 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q134 q59) (Tropic.Op.subRow q11 q84 q36) (Tropic.X.NF.atom q11 q84) q50 q150
   have q152 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q121
   have q153 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q121
   have q154 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q95 q63 q64
   have q155 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q154 q153
   have q156 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q155 q66 q152
   have q157 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q110 q148) (Tropic.X.NF.atom q11 q110) q151 q156
   have q158 := @Iff.mp (q110 = Scale.R.val (q83 - (q6 + q7))) (Tropic.Good q11 false false (Tropic.Op.sub q11 q110 q148)) (Tropic.Op.eqSub q11 q110 q148) (@Iff.mp _ _ (@RTrop.eq _ _ _) (@conservation z qi1 m p I qi2 d b x))
   have q159 := Tropic.X.D.good _ _ q14 _ _ _ q157 (Tropic.Step.of_zero _ _ false q158)
   have q160 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q161 := Tropic.X.NF.sub q11 q19 q15 q16 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q99 q129 (Tropic.Op.subRow q11 q19 q15) rfl (Tropic.X.NF.atom q11 q15) q160
   let q162 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   have q163 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q162)
   have q164 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q107 q163
   have q165 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q17 q16) (Tropic.X.NF.atom q11 q17) q161 q164
   have q166 := Tropic.X.D.good _ true q14 false _ _ q165 (Tropic.Op.maxX q11 q16 q19)
   have q167 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q162 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q169 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q162 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q170 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q11) q99 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q162) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q162) (@Cash.Proof.z (Hy ℝ)
     (Tropic.X.NF.setup q11)) q99 q169 q100
   have q172 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) q47 q99
   have q173 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q85) q45) q121)
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q99 q47)
   have q174 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q172 q173
   have q175 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q78
   have q176 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q11) q78 q129 q99 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q78 q160 q175
   have q177 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) q143 q59 q99 q47 q78 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q78 q176 q54 q175
   have q178 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q78
   have q179 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q120 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q180 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q181 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q11) q86 q58 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q85) q45 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) q180 q51 q64
   have q182 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q181 q179 q64
   have q183 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q182 q177 q178
   have q185 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q193 := @Iff.mp _ (¬Tropic.Cmp q11 q2 q22 q17) (@Iff.refl _) (@nn _ qi1 m p _ qi2 d b qi3 y)
   have q195 := Tropic.checked q11 q113 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q197 := fun (q1 : ¬AlmostLE q2 q5 q8) => have q23 := (fun (q21 : ¬Tropic.Cmp q11 q2 q22 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :); have q33 := (fun (q18 : ¬Tropic.Cmp q11 q12 q14 q20) => have q31 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.small _ false _ false _ _ q30 q18) (Tropic.X.NF.atom q11 q14) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q26 q31 :) :); have q34 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q23) q26 :); have q74 := (fun (q72 : ¬Tropic.Good q11 false false (Tropic.Op.sub q11 q14 q13)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q34 (Tropic.Op.maxComp q11 q13 q19 q72) :);
     have q75 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q74) :); have q81 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q14 _ _ _ q71 q75) q80 :); have q115 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q11 q113 1 q22 7 rfl rfl) _ _ (Tropic.spot_intro q11 q113 2 q14 7 rfl rfl) (Classical.byContradiction q23) q26 (Tropic.Mag.rootMark q11 q2) :); have q119 := (fun (q111 : Tropic.Promo q11 true q14 q110) =>
     have q112 := (Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.promo_cmp _ _ _ _ q111) q34 :); have q116 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q11 q113 2 q14 7 rfl rfl) _ _ (Tropic.spot_intro q11 q113 3 q110 7 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q111) q34 (Tropic.Mag.twoMark q11 q2) :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q113 3 q110 7 rfl rfl) _ _ (Tropic.spot_intro q11 q113 1 q22 7 rfl rfl) q114 q112 _
     (Tropic.Mag.plus _ _ _ _ q115 _ q116) q117 :); (Tropic.Mag.finish _ _ q118 :) :); have q122 := (Tropic.X.D.lack q11 q14 true q110 q121 (Tropic.X.NF.atom q11 q110) q119 :); have q132 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q106 q109) (Tropic.X.D.negate _ _ _ _ _ q122 q123) q131 :); have q191 := (fun (q9 : ¬Tropic.Cmp q11 q12 q14 q17) => have q168 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.atom q11 q17) q9 :);
     have q171 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q168 q167) q166 q170 :); have q184 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q81 q132 q147) (Tropic.X.D.plus _ _ _ _ _ _ q159 q171 q174) q183 :);
     have q186 := (Tropic.X.D.doneNeg q11 true q14 q78 q28 q184 (Tropic.X.NF.atom q11 q14) q185 :); have q187 := (Tropic.X.D.good _ _ q20 _ _ q28 (Tropic.X.NF.atom q11 q14) q186 :); have q188 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q187 q76) q30 q185 :); have q189 := (Tropic.Step.sign_zero _ q20 (Tropic.Op.maxY q11 q13 q19) q188 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q34 q189 :) :);
     have q192 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q191) q34 :); have q194 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q113 2 q14 7 rfl rfl) _ _ (Tropic.spot_intro q11 q113 0 q17 7 rfl rfl)
     (Classical.byContradiction q191) q34 (Tropic.Mag.twoMark q11 q2) :); have q196 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q113 0 q17 7 rfl rfl) _ _ (Tropic.spot_intro q11 q113 1 q22 7 rfl rfl) q193 q192 _
     (Tropic.Mag.plus _ _ _ _ q115 _ q194) q195 :); (Tropic.Mag.finish _ _ q196 :)
   exact Classical.byContradiction q197)

/-- Replace left cut alone. -/
theorem Crisp.holds {b : d.Band} {x : (p.V.pow I).Sector} (h : b.Crisp x)
    {y : (p.V.pow I).Sector} (le : y.lo ≤ x.hi) :
    (b.level y).val ≤ₐ[compileScale.v] (b.level x).val := by
  have g := h.compete ⟨_,_,le⟩
  change (b.level y + b.rival x).val ≤ₐ[compileScale.v] _ at g
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   let q2 := Scale.R.val (level b y)
   let q3 := Scale.R.val (level b x)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.two q6
   let q8 := q2 - q3
   let q9 := max q8 0
   let q10 := Scale.R.val (level b y + rival b x) - Scale.R.val (level b x + rival b x)
   let q11 := max q10 0
   let q13 := Tropic.Step.zero q6
   let q14 := Tropic.Op.sub q6 q9 q13
   let q16 := Tropic.Step.one q6
   have q18 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q19 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 5) q16) (@Iff.refl _) q18
   have q20 := Tropic.Step.cmp_link q6 (Scale.v compileScale) (Ej 5) q16 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q19)
   let q21 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q22 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q21
   have q23 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q22
   have q24 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) _ (Tropic.Op.subRow q6 q9 q13) (Tropic.X.NF.atom q6 q9) (@Eq.refl (Hy ℝ) q13) q23
   let q29 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   have q30 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q31 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q32 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q31
   have q33 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q32
   have q34 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q30 q33
   have q35 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q2 q3) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.atom q6 q3) q34
   have q36 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q37 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q38 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q22
   have q39 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q31) q22 q32 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q22 q37 q38
   have q40 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q39 q36 q23
   have q41 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q9 q8) (Tropic.X.NF.atom q6 q9) q35 q40
   have q46 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
   have q47 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q48 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q21
   have q49 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q31) q22 q32 q48 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q37 q47 q46
   have q50 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q49 q36 q46
   let q52 := Scale.R.val (rival b x)
   let q53 := q2 + q52
   let q54 := q3 + q52
   let q55 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q52 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
   let q56 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q32 q55
   have q57 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q32 q55
   have q58 := Tropic.X.NF.add q6 q2 q52 q53 q32 q55 q56 (@Eq.refl (Hy ℝ) q53) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.atom q6 q52) q57
   let q59 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q29
   have q60 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q59 q55
   let q61 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q55 q59
   have q62 := Tropic.X.NF.add q6 q3 q52 q54 q59 q55 q61 (@Eq.refl (Hy ℝ) q54) (Tropic.X.NF.atom q6 q3) (Tropic.X.NF.atom q6 q52) q60
   have q63 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q55
   have q64 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q30 q63
   have q65 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q64 q57
   have q66 := Tropic.X.NF.sub q6 q53 q54 q10 q56 q61 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q32 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q29)) (Tropic.Op.subRow q6 q53 q54) q58 q62 q65
   let q67 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q68 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q67
   have q69 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q68
   have q70 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q36 q69
   have q71 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q68
   have q72 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q37 q70 q71
   have q73 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q11 q10) (Tropic.X.NF.atom q6 q11) q66 q72
   have q74 := Tropic.X.D.good _ true q9 false _ _ q73 (Tropic.Op.maxX q6 q10 q13)
   have q76 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q78 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q79 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q59
   have q80 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q6) q68 q59 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q67) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q59 q78 q79
   have q81 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q31) q59
   have q82 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q80 q81
   have q83 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q48
   have q84 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q85 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q48
   have q86 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q6) q32 q48 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q31) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q48 q84 q85
   have q87 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q86 q30 q83
   have q89 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q97 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 0 (fun h => q11) (Tropic.fork q6 1 (fun h => q16) fun h => q9) }
   have q98 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v compileScale) q16 q11) (@Iff.refl _) g
   have q101 := Tropic.checked q6 q97 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q103 := fun (q1 : ¬AlmostLE (Scale.v compileScale) q2 q3) => have q17 := (fun (q15 : ¬Tropic.Cmp q6 (Scale.v compileScale) q16 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q15) :); have q27 := (fun (q12 : ¬Tropic.Cmp q6 q7 q9 q14) =>
     have q25 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q24 q12) (Tropic.X.NF.atom q6 q9) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q17) q20 q25 :) :); have q28 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q17) q20 :); have q44 := (fun (q42 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q9 q8)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) q28 (Tropic.Op.maxComp q6 q8 q13 q42) :);
     have q45 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q44) :); have q51 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q9 _ _ _ q41 q45) q50 :); have q95 := (fun (q4 : ¬Tropic.Cmp q6 q7 q9 q11) =>
     have q75 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.atom q6 q11) q4 :); have q77 := (Tropic.X.D.negate q6 true q9 q68 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q67) q75 q76 :);
     have q88 := (Tropic.X.D.plus _ _ _ _ _ _ q51 (Tropic.X.D.plus _ _ _ _ _ _ q77 q74 q82) q87 :); have q90 := (Tropic.X.D.doneNeg q6 true q9 q48 q22 q88 (Tropic.X.NF.atom q6 q9) q89 :); have q91 := (Tropic.X.D.good _ _ q14 _ _ q22
     (Tropic.X.NF.atom q6 q9) q90 :); have q92 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q91 q47) q24 q89 :); have q93 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxY q6 q8 q13) q92 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q27) q28 q93 :) :); have q96 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q95) q28 :); have q99 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q97 1 q16 7 rfl rfl) _ _
     (Tropic.spot_intro q6 q97 2 q9 7 rfl rfl) (Classical.byContradiction q17) q20 (Tropic.Mag.rootMark q6 (Scale.v compileScale)) :); have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q97 2 q9 7 rfl rfl) _ _
     (Tropic.spot_intro q6 q97 0 q11 7 rfl rfl) (Classical.byContradiction q95) q28 (Tropic.Mag.twoMark q6 (Scale.v compileScale)) :); have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q97 0 q11 7 rfl rfl) _ _
     (Tropic.spot_intro q6 q97 1 q16 7 rfl rfl) q98 q96 _ (Tropic.Mag.plus _ _ _ _ q99 _ q100) q101 :); (Tropic.Mag.finish _ _ q102 :)
   exact Classical.byContradiction q103)
