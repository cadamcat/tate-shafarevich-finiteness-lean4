-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Flux.Embed
public import OAI.NumberTheory.EllipticRank.Flux.Security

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

namespace Seat

/-- Price cap and monotonicity (on safe cuts, through fee scale), with
  seat dimension moderate at pay scale. Holds through `Big` by embedding and additivity. -/
structure Rated (a : p.Seat) : Prop where
  mass : payScale.Mod a.X.dim.val
  cap (j) : a.price j ⊤ ≤ (p.target j / 1000) * a.X.dim
  mono (j) {U V} : a.Safe U → a.Safe V → U ≤ V →
    (a.price j U).val ≤ₐ[feeScale.v] (a.price j V).val

theorem mono_of_embed {a : p.Seat} (e : Embed a (p.deck Big)) (j : p.tests)
    {U V} (u : a.Safe U) (v : a.Safe V) (le : U ≤ V) :
    (a.price j U).val ≤ₐ[feeScale.v] (a.price j V).val := by
  rw [← e.score (score_price j) U, ← e.score (score_price j) V]
  have s {W} (w : a.Safe W) : p.Sync (e.f.image W) := by
    apply Safe.sync
    rw [Safe, neg_inj.mp (e.score score_security W)]
    exact w
  exact p.ok.price_mono j (s u) (s v) (e.f.image_mono le)

theorem pow_price_top (a : p.Seat) (j : p.tests) :
    (a.pow I).price j ⊤ = z.G.res (hcard I) * a.price j ⊤ := by
  simpa only [HX.Obj.Sub.pow_top] using (score_price j).pow a ⊤ I

end Seat

theorem Seat.pow_mass (a : p.Seat) :
    (a.pow I).X.dim = z.G.res (hcard I) * a.X.dim := by
  simpa only [one_mul,HX.Obj.Sub.pow_top,HX.Obj.Sub.dim_top] using
    (Score.dim_rate 1).pow a ⊤ I

theorem base_rated (p : Job m) : p.base.Rated where
  mass := by change payScale.Mod p.V.dim.val; (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1
                                               have q2 := Input.instLightGMarks z
                                               let q3 := Scale.R.val (Obj.dim p.V)
                                               have q4 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
                                               have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                               let q7 := Tropic.Step.one q6
                                               have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 5) q7) (@Iff.refl _) q4
                                               have q9 := Tropic.Step.cmp_link q6 (Scale.v compileScale) (Ej 5) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                               let q10 := Tropic.Step.cost q6 (Scale.v compileScale)
                                               have q11 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q10) (Tropic.fork q6 1 (fun h => q7) fun h => Scale.v compileScale)) (Tropic.fork q6 4
                                                 (Tropic.fork q6 3 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5)) (Tropic.fork q6 5 (fun h => Ej 14) fun h => q3)) }) 4 (Tropic.Step.cost q6 (Ej 5)) 7 rfl rfl
                                               have q12 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 0) (Ej 5)) (Scale.v payScale))
                                               have q13 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12)
                                               have q14 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q11 q13) _ (@Tropic.Mag.weak q6 _ _ _ _ _ (@Tropic.spot_intro q6 _ 3 _ 7 rfl rfl) _ _ q11 (@Tropic.Step.cost_lb q6 _)
                                                 (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.twoMark q6 _))
                                               have q15 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q7 7 rfl rfl))) _ q14
                                               have q16 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q10) (Tropic.fork q6 1 (fun h => q7) fun h => Scale.v compileScale)) (Tropic.fork q6 4
                                                 (Tropic.fork q6 3 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5)) (Tropic.fork q6 5 (fun h => Ej 14) fun h => q3)) }) 1 q7 7 rfl rfl
                                               have q17 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q10) (Tropic.fork q6 1 (fun h => q7) fun h => Scale.v compileScale)) (Tropic.fork q6 4
                                                 (Tropic.fork q6 3 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5)) (Tropic.fork q6 5 (fun h => Ej 14) fun h => q3)) }) 3 (Ej 5) 7 rfl rfl
                                               have q18 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q10) (Tropic.fork q6 1 (fun h => q7) fun h => Scale.v compileScale)) (Tropic.fork q6 4
                                                 (Tropic.fork q6 3 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5)) (Tropic.fork q6 5 (fun h => Ej 14) fun h => q3)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))))) 7 rfl rfl
                                               have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q17 q8 q9 _ q15 q18
                                               have q20 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 14 rfl)
                                               have q21 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 5) (Ej 14) q7) (@Iff.refl _) q20
                                               have q22 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 5 _ 7 rfl rfl) _ _ q16 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q21) (@Tropic.Mag.rightMark q6 _ _ _ q12)
                                               have q23 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q10) (Tropic.fork q6 1 (fun h => q7) fun h => Scale.v compileScale)) (Tropic.fork q6 4
                                                 (Tropic.fork q6 3 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5)) (Tropic.fork q6 5 (fun h => Ej 14) fun h => q3)) }) 5 (Ej 14) 7 rfl rfl
                                               have q24 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q10) (Tropic.fork q6 1 (fun h => q7) fun h => Scale.v compileScale)) (Tropic.fork q6 4
                                                 (Tropic.fork q6 3 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5)) (Tropic.fork q6 5 (fun h => Ej 14) fun h => q3)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 5))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 5))))) 7 rfl rfl
                                               have q25 := Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q23 q21 q9 _ q22 q24
                                               have q28 := fun (q26 : Tropic.Good q6 false false q3) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6
                                                 (Tropic.Step.zero q6) q3) (@Iff.mp _ _ (@RTrop.lt _ _ _) (@And.left _ _ (@tape_size z qi1 m p))) (Tropic.Step.of_zero q6 q3 true q26)
                                               let q30 := Tropic.Step.two q6
                                               have q33 := fun (q31 : Tropic.Good q6 false false q10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q31)
                                               have q34 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q10) (Tropic.fork q6 1 (fun h => q7) fun h => Scale.v compileScale)) (Tropic.fork q6 4
                                                 (Tropic.fork q6 3 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5)) (Tropic.fork q6 5 (fun h => Ej 14) fun h => q3)) }) 0 q10 7 rfl rfl
                                               have q35 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 0) (Ej 5)) (Scale.v payScale))
                                               have q43 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q10) (Tropic.fork q6 1 (fun h => q7) fun h => Scale.v compileScale)) (Tropic.fork q6 4
                                                 (Tropic.fork q6 3 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5)) (Tropic.fork q6 5 (fun h => Ej 14) fun h => q3)) }) 2 (Scale.v compileScale) 7 rfl rfl
                                               have q51 := fun (q1 : ¬Scale.Mod payScale q3) => have q42 := (fun (q29 : Tropic.Cmp q6 q30 q10 q7) => have q36 := (Tropic.Mag.weak _ _ _ _ _ _ q34 _ _ q16 q29 q33 q35 :);
                                                 have q37 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q16))) _ q36 :); have q38 := (Tropic.Mag.forceMark _ _ _ _ _
                                                 (@Tropic.spot_intro q6 _ 0 q10 7 rfl rfl) _ q37 (@Tropic.checked q6 _ _ 7 rfl rfl) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 6 q3 7 rfl rfl) _ _ q16 (@And.left _ _
                                                 (@And.right _ _ (@tape_size z qi1 m p))) q28 q38 :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (@Tropic.spot_intro q6 _ 6 q3 7 rfl rfl) q1 q9 _ q39
                                                 (@Tropic.checked q6 _ _ 7 rfl rfl) :); have q41 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q25) q40 :); (Tropic.Mag.finish _ _ q41 :) :);
                                                 have q44 := (Tropic.Mag.weak _ _ _ q30 _ _ q34 _ _ q43 (Tropic.Step.cost_ub _ _ q42) q33 q35 :); have q45 := (Tropic.Mag.plus _ _ _ _ q44 _ (@Tropic.Mag.weak q6 _ _ _ _ _ q43 q7 _ q16
                                                 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q6 q30 q10 _ (Tropic.Step.cost_ub _ _ q42) q33) q13) :); have q46 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _
                                                 (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q16))) _ q45 :); have q47 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q10 7 rfl rfl) _ q46
                                                 (@Tropic.checked q6 _ _ 7 rfl rfl) :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 6 q3 7 rfl rfl) _ _ q16 (@And.left _ _ (@And.right _ _
                                                 (@tape_size z qi1 m p))) q28 q47 :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (@Tropic.spot_intro q6 _ 6 q3 7 rfl rfl) q1 q9 _ q48 (@Tropic.checked q6 _ _ 7 rfl rfl) :);
                                                 have q50 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q25) q49 :); (Tropic.Mag.finish _ _ q50 :)
                                               exact Classical.byContradiction q51)
  cap j := by
    have h : (p.base.pow Big).price j ⊤ ≤ _ * (p.base.pow Big).X.dim := p.ok.price_top j
    rw [Seat.pow_price_top,Seat.pow_mass,mul_left_comm] at h
    exact le_of_mul_le_mul_left h (by rw [Big,hcard_hFin]; (set_option backward.isDefEq.respectTransparency false in
                                                            rename_i qi1
                                                            let q2 : (Hy ℝ) := hnatCast (EjN 12)
                                                            have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
                                                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                            let q6 := Tropic.Step.one q5
                                                            have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 5) q6) (@Iff.refl _) q3
                                                            have q8 := Tropic.Step.cmp_link q5 (Scale.v compileScale) (Ej 5) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                            let q9 := Ej 12
                                                            have q10 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Ej 0) (Ej 5)) q9) (Scale.v z.G))
                                                            have q11 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)
                                                            let q12 := Scale.R.val (Scale.res z.G q2)
                                                            let q13 := q2 - q12
                                                            let q14 := Q 510000000
                                                            let q15 := Tropic.Step.cost q5 q14
                                                            have q16 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h =>
                                                                                                  Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 3 (fun h => q9) fun h => Tropic.Step.cost q5 q9))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h =>
                                                              Ej 50) fun h => q13) (Tropic.fork q5 7 (fun h => q15) (Tropic.fork q5 8 (fun h => q14) fun h => q2))) }) 2 (Tropic.Step.cost q5 (Ej 5)) 9 rfl rfl
                                                            have q17 := Tropic.Mag.marked _ _ _ _ _ q16 (Tropic.Mag.rightMark _ _ _ _ q11)
                                                            have q18 := Tropic.Mag.plus _ _ _ _ q17 _ (@Tropic.Mag.weak q5 _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 _ 9 rfl rfl) _ _ q16 (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                              (@Tropic.Mag.twoMark q5 _))
                                                            have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 9 rfl rfl))) _ q18
                                                            have q20 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h =>
                                                                                                  Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 3 (fun h => q9) fun h => Tropic.Step.cost q5 q9))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h =>
                                                              Ej 50) fun h => q13) (Tropic.fork q5 7 (fun h => q15) (Tropic.fork q5 8 (fun h => q14) fun h => q2))) }) 0 q6 9 rfl rfl
                                                            have q21 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h =>
                                                                                                  Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 3 (fun h => q9) fun h => Tropic.Step.cost q5 q9))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h =>
                                                              Ej 50) fun h => q13) (Tropic.fork q5 7 (fun h => q15) (Tropic.fork q5 8 (fun h => q14) fun h => q2))) }) 1 (Ej 5) 9 rfl rfl
                                                            have q22 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5
                                                                                               (Ej 5)) (Tropic.fork q5 3 (fun h => q9) fun h => Tropic.Step.cost q5 q9))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Ej 50) fun h => q13)
                                                              (Tropic.fork q5 7 (fun h => q15) (Tropic.fork q5 8 (fun h => q14) fun h => q2))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus
                                                              (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                            have q23 := Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ q21 q7 q8 _ q19 q22
                                                            have q24 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 12 rfl)
                                                            have q25 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 5) q9 q6) (@Iff.refl _) q24
                                                            let q26 := Tropic.Step.two q5
                                                            have q27 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h =>
                                                                                                  Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 3 (fun h => q9) fun h => Tropic.Step.cost q5 q9))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h =>
                                                              Ej 50) fun h => q13) (Tropic.fork q5 7 (fun h => q15) (Tropic.fork q5 8 (fun h => q14) fun h => q2))) }) 3 q9 9 rfl rfl
                                                            have q28 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h =>
                                                                                                  Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 3 (fun h => q9) fun h => Tropic.Step.cost q5 q9))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h =>
                                                              Ej 50) fun h => q13) (Tropic.fork q5 7 (fun h => q15) (Tropic.fork q5 8 (fun h => q14) fun h => q2))) }) 4 (Tropic.Step.cost q5 q9) 9 rfl rfl
                                                            have q29 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Ej 0) (Ej 5)) q9) (Scale.v z.G))
                                                            have q30 := Tropic.Mag.weak _ _ _ q26 _ _ q27 _ _ q28 (Tropic.Step.cost_lb q5 q9) (Tropic.Step.cmp_z _ _ _ _ q25) q29
                                                            have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q9 _ (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q9
                                                              (Tropic.Mag.leftMark _ _ _ _ q10))) _ q30
                                                            have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q20)) _ q31
                                                            have q33 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5
                                                                                               (Ej 5)) (Tropic.fork q5 3 (fun h => q9) fun h => Tropic.Step.cost q5 q9))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Ej 50) fun h => q13)
                                                              (Tropic.fork q5 7 (fun h => q15) (Tropic.fork q5 8 (fun h => q14) fun h => q2))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.plus
                                                              (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))))) 9 rfl rfl
                                                            have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ q27 q25 q8 _ q32 q33
                                                            have q35 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 12) 50 rfl)
                                                            have q36 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (Ej 50) q6) (@Iff.refl _) q35
                                                            have q37 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) _ _ q20 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q36) (@Tropic.Mag.rightMark q5 _ _ _ q10)
                                                            have q38 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h =>
                                                                                                  Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 3 (fun h => q9) fun h => Tropic.Step.cost q5 q9))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h =>
                                                              Ej 50) fun h => q13) (Tropic.fork q5 7 (fun h => q15) (Tropic.fork q5 8 (fun h => q14) fun h => q2))) }) 5 (Ej 50) 9 rfl rfl
                                                            have q39 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5
                                                                                               (Ej 5)) (Tropic.fork q5 3 (fun h => q9) fun h => Tropic.Step.cost q5 q9))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Ej 50) fun h => q13)
                                                              (Tropic.fork q5 7 (fun h => q15) (Tropic.fork q5 8 (fun h => q14) fun h => q2))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) 9 rfl rfl
                                                            have q40 := Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ q38 q36 q8 _ q37 q39
                                                            have q41 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q23 q34) q40
                                                            have q49 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                                              (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q50 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                                              (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q51 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1)
                                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                            have q52 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q50 q51
                                                            have q53 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 q9) (Tropic.X.NF.atom q5 q2) (Tropic.X.NF.atom q5 q9) q52
                                                            have q54 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q9) (@EjN_cast _))
                                                            have q55 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                                                            have q56 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                                              (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q57 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q56 q50 q55
                                                            have q58 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q53 q54) q57
                                                            have q59 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1)
                                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                            have q60 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q50 q59
                                                            have q62 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                                              (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q65 := fun (q42 : ¬Tropic.Cmp q5 (Scale.v z.G) q2 q6) => have q47 := (fun (q43 : Tropic.Promo q5 true q2 q9) => have q44 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 _ _ _
                                                              (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q20)) _ (@Tropic.Mag.marked q5 _ _ q9 _ q28 (@Tropic.Mag.rightMark q5 _ _ q9 (Tropic.Mag.leftMark _ _ _ _ q10)))) _
                                                              (@Tropic.Mag.plus q5 _ _ _ q30 _ (@Tropic.Mag.weak q5 _ _ q26 q2 _ (@Tropic.spot_intro q5 _ 9 q2 9 rfl rfl) q9 _ q27 (@Tropic.Step.promo_cmp q5 q2 q9 _ q43)
                                                              (@Tropic.Step.cmp_z q5 _ q2 q6 q42) q29)) :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ (@Tropic.spot_intro q5 _ 9 q2 9 rfl rfl) q42 q8 _ q44
                                                              (@Tropic.checked q5 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q41 q45) :) :); have q48 := (Tropic.X.D.lack q5 q2 true q9 (@Cash.Proof.leaf (Hy ℝ)
                                                              (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                              (Tropic.X.NF.atom q5 q9) q47 :); have q61 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q48 q49) q58 q60 :); have q63 := (Tropic.X.D.doneNeg _ _ _ _ _ q61
                                                              (Tropic.X.NF.atom q5 q2) q62 :); have q64 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (EjN 12)) q63 :); (Tropic.Step.cmp_z _ _ _ _ q42 q64 :)
                                                            have q66 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q2) (Classical.byContradiction q65)
                                                            have q67 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.G) q6 q13) (@Iff.refl _) q66
                                                            let q72 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                            have q74 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q75 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q76 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1)
                                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                            have q77 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q75 q76
                                                            have q78 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 q12) (Tropic.X.NF.atom q5 q2) (Tropic.X.NF.atom q5 q12) q77
                                                            have q80 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q75 q56 q55
                                                            have q81 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1)
                                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                            have q82 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q75 q81
                                                            have q84 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Ej 0) q14)) (Tropic.Op.eqSub q5 (Ej 0) q14) (And.left (And.right (Ej_trigger 5)))
                                                            have q85 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                                              (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                            have q86 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 0)
                                                              (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                            have q87 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q85 q86
                                                            have q88 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (Ej 0) q14) (Tropic.X.NF.atom q5 (Ej 0)) (Tropic.X.NF.atom q5 q14) q87
                                                            have q89 := Tropic.X.D.good _ _ q14 _ _ _ q88 (Tropic.Step.of_zero _ _ false q84)
                                                            have q90 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q9) (@EjN_cast _))
                                                            have q91 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q50 q86
                                                            have q92 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (Ej 0) q9) (Tropic.X.NF.atom q5 (Ej 0)) (Tropic.X.NF.atom q5 q9) q91
                                                            have q93 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 0) q9)) (Tropic.Op.leSub q5 (Ej 0) q9) (@And.left _ _ (@Ej_trigger _))
                                                            have q94 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                                              (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q95 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q50 q94 q55
                                                            have q96 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q14 _ _ _ q92 q93) q95
                                                            have q97 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 0)
                                                              (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                            have q98 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q50 q97
                                                            have q99 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1)
                                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Ej 0) (nat_lit 1)
                                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                            have q100 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q98 q99
                                                            have q101 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q14 _ _ _ q53 q90) q96 q100
                                                            have q102 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q94 q51
                                                            have q103 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14 (nat_lit 1)
                                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1)
                                                              (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                            have q104 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q102 q103
                                                            have q105 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q14
                                                              (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                            have q106 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q62 q105
                                                            have q114 := fun (q112 : Tropic.Good q5 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q14) (@And.left _ _
                                                              (@Q_large _)) (Tropic.Step.of_zero q5 q14 true q112)
                                                            have q115 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Ej 0) (Ej 5)) q9) (Scale.v z.G)) _ (@Tropic.Mag.negUnit q5 _ _
                                                              (@Tropic.Mag.ofOne q5 _ _ q20))
                                                            have q116 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h =>
                                                                                                   Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 3 (fun h => q9) fun h => Tropic.Step.cost q5 q9))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h =>
                                                              Ej 50) fun h => q13) (Tropic.fork q5 7 (fun h => q15) (Tropic.fork q5 8 (fun h => q14) fun h => q2))) }) 7 q15 9 rfl rfl
                                                            have q117 := Tropic.Mag.scaleLB _ _ (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Ej 0) (Ej 5)) q9) (Scale.v z.G)) _ _ q116
                                                            have q121 := fun (q119 : Tropic.Good q5 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q119)
                                                            have q127 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h =>
                                                                                                   Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 3 (fun h => q9) fun h => Tropic.Step.cost q5 q9))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h =>
                                                              Ej 50) fun h => q13) (Tropic.fork q5 7 (fun h => q15) (Tropic.fork q5 8 (fun h => q14) fun h => q2))) }) 8 q14 9 rfl rfl
                                                            have q128 := @Iff.mp _ (¬Tropic.Cmp q5 q26 q14 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                            have q129 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Ej 5) (Tropic.fork q5 2 (fun h =>
                                                                                                Tropic.Step.cost q5 (Ej 5)) (Tropic.fork q5 3 (fun h => q9) fun h => Tropic.Step.cost q5 q9))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h =>
                                                              Ej 50) fun h => q13) (Tropic.fork q5 7 (fun h => q15) (Tropic.fork q5 8 (fun h => q14) fun h => q2))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 8))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7)))
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))))))) 9 rfl rfl
                                                            have q131 := fun (q118 : Tropic.Cmp q5 q26 q15 q6) => have q122 := (Tropic.Mag.weak _ _ _ _ _ _ q116 _ _ q20 q118 q121 (Tropic.Mag.rootMark q5 q26) :);
                                                              have q123 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q26 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q20))) _ q122 :);
                                                              have q124 := (Tropic.Mag.forceMark _ _ _ _ _ q116 _ q123 (@Tropic.checked q5 _ _ 9 rfl rfl) :); have q125 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q116 q124) _
                                                              (@Tropic.Mag.weak q5 _ q26 q26 q14 _ (@Tropic.spot_intro q5 _ 8 q14 9 rfl rfl) q15 _ q116 (@Tropic.Step.cost_lb q5 q14) q114 (Tropic.Mag.rootMark q5 q26)) :);
                                                              have q126 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q26 _ (@Tropic.Mag.ofOne q5 _ _ q20)) _ q125 :);
                                                              have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ q127 q128 q8 _ q126 q129 :); (Tropic.Mag.finish _ _ q130 :)
                                                            have q132 := Tropic.Mag.weak _ _ _ q26 _ _ q116 _ _ (@Tropic.spot_intro q5 _ 8 q14 9 rfl rfl) (Tropic.Step.cost_ub _ _ q131) q121 q29
                                                            have q137 := fun (q1 : ¬0 < Scale.res z.G q2) => have q71 := (fun (q69 : ¬Tropic.Good q5 true true q12) => q1 (@Iff.mpr _ _ (@RTrop.lt _ _ _) (@Iff.mpr _ _
                                                              (@Tropic.Op.ltNot q5 _ q12) q69)) :); have q73 := (Tropic.X.D.good q5 true q14 true q12 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q72) (Tropic.X.NF.atom q5 q12)
                                                              (Classical.byContradiction q71) :); have q110 := (fun (q68 : ¬Tropic.Promo q5 true q14 q13) => have q79 := (Tropic.X.D.lack q5 q14 true q13 (@Cash.Proof.node (Hy ℝ)
                                                              (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q72) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                                              (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) q78 q68 :); have q83 := (Tropic.X.D.plus _ _ _ _ _ _
                                                              (Tropic.X.D.negate _ _ _ _ _ q73 q74) (Tropic.X.D.negate _ _ _ _ _ q79 q80) q82 :); have q107 := (Tropic.X.D.plus _ _ _ _ _ _ q83
                                                              (Tropic.X.D.plus _ _ _ _ _ _ q89 q101 q104) q106 :); have q108 := (Tropic.X.D.doneNeg _ _ _ _ _ q107 (Tropic.X.NF.atom q5 q14) q85 :); (@Iff.mp (0 < q14)
                                                              (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q14) (@And.left _ _ (@Q_large _)) q108 :) :); have q111 := (Tropic.Step.promo_cmp _ _ _ _
                                                              (Classical.byContradiction q110) :); have q133 := (Tropic.Mag.plus _ _ _ _ q132 _ (@Tropic.Mag.weak q5 _ _ q26 q14 _ q127 q13 _
                                                              (@Tropic.spot_intro q5 _ 6 q13 9 rfl rfl) q111 q114 q29) :); have q134 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q115 _ q117) _ q133 :);
                                                              have q135 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 6 q13 9 rfl rfl) _ _ q20 q67 (Tropic.Step.cmp_link _ q26 _ _ q111 q114) _ q134
                                                              (@Tropic.checked q5 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q41 q135) :)
                                                            exact Classical.byContradiction q137))
  mono j {_ _} := by
    have h : 0 < EjN 12 := by exact_mod_cast (show (0 : ℝˢ) < EjN 12 by (set_option backward.isDefEq.respectTransparency false in
                                                                         let q2 : (Hy ℝ) := hnatCast (EjN 12)
                                                                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                         let q5 := Q 510000000
                                                                         have q9 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                                           (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q10 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 12) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                                           (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q11 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q2
                                                                           (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                                         have q12 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q10 q11
                                                                         have q13 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q2 (Ej 12)) (Tropic.X.NF.atom q4 q2) (Tropic.X.NF.atom q4 (Ej 12)) q12
                                                                         have q14 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q2 _) (@EjN_cast _))
                                                                         have q15 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                                           (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q16 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4)
                                                                           (Ej 12) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                                         have q17 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q15 q16
                                                                         have q19 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4)
                                                                           (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                                         have q20 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q10 q19
                                                                         have q21 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) (Ej 12)) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 (Ej 12)) q20
                                                                         have q22 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) (Ej 12))) (Tropic.Op.leSub q4 (Ej 0) (Ej 12)) (@And.left _ _ (@Ej_trigger _))
                                                                         have q23 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                                           (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q24 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                                                                         have q25 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q23 q10 q24
                                                                         have q26 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q5 _ _ _ q21 q22) q25
                                                                         have q27 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q5)) (Tropic.Op.eqSub q4 (Ej 0) q5) (And.left (And.right (Ej_trigger 0)))
                                                                         have q28 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                                           (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q29 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q28 q19
                                                                         have q30 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) q5) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 q5) q29
                                                                         have q31 := Tropic.X.D.good _ _ q5 _ _ _ q30 (Tropic.Step.of_zero _ _ false q27)
                                                                         have q32 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                                           (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q33 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4)
                                                                           (Ej 12) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                                         have q34 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q32 q33
                                                                         have q35 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4)
                                                                           (Ej 12) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                                                           (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                                         have q36 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q34 q35
                                                                         have q37 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5
                                                                           (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                                                         have q38 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q10 q37
                                                                         have q42 := fun (q1 : ¬0 < q2) => have q7 := (fun (q6 : ¬Tropic.Good q4 true true q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ q2) q6) :);
                                                                           have q8 := (Tropic.X.D.good q4 true q5 true q2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q2
                                                                           (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (Tropic.X.NF.atom q4 q2) (Classical.byContradiction q7) :); have q18 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                           (Tropic.X.D.negate _ _ _ _ _ q8 q9) (Tropic.X.D.good _ _ q5 _ _ _ q13 q14) q17 :); have q39 := (Tropic.X.D.plus _ _ _ _ _ _ q18
                                                                           (Tropic.X.D.plus _ _ _ _ _ _ q26 q31 q36) q38 :); have q40 := (Tropic.X.D.doneNeg _ _ _ _ _ q39 (Tropic.X.NF.atom q4 q5) q28 :);
                                                                           (@Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _)) q40 :)
                                                                         exact Classical.byContradiction q42))
    have ne : Nonempty Big := by unfold Big; (suffices q0 : ∀ (capture : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture) → Nonempty (Fin capture) from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 have q15 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :);
                                                   have q13 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (EjN 12) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (EjN 12) _ q2 q4 q3 :);
                                                   have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q12 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) =>
                                                   have q9 := (Transfer.tr_nonempty (HFin (EjN 12)) _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
                                                   (@Rep.reidx q1 _ _ _ q2 q3 q7))) :); have q11 := (Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0 _ (q8 q10)) :); (Transfer.doneBase q7.stage _ q11 :) :);
                                                   (Transfer.dischargeProof _ _ _ h _ q6 q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :)
                                                 exact Transfer.doneClose _ _ q15); clear h; intro capture h); exact ⟨⟨0,h⟩⟩
    exact Seat.mono_of_embed (.single p.base ne.some) j

theorem deck_rated (p : Job m) (hI : hcard I ≤ hcard Big) : (p.deck I).Rated where
  mass := by
    rw [deck,Seat.pow_mass]
    rw [Big,hcard_hFin] at hI
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 : (Hy ℝ) := hnatCast (hcard I)
     have q3 := Input.instLightGMarks z
     have q4 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Tropic.Step.one q6
     have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 5) q7) (@Iff.refl _) q4
     have q9 := Tropic.Step.cmp_link q6 (Scale.v compileScale) (Ej 5) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
     let q10 := Scale.R.val (Scale.res z.G q2)
     let q11 := Scale.R.val (Obj.dim (base p).X)
     let q12 := q10 * q11
     let q13 := q2 - q10
     have q14 := Tropic.spot_intro q6 ({ base := 15, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q12) fun h => q13)) (Tropic.fork q6 3 (fun h => q10) (Tropic.fork q6 4 (fun h => q11)
                                           fun h => Ej 14))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 7 (fun h => Ej 50) fun h => q2)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
       Tropic.Step.cost q6 (Ej 12)) fun h => Ej 12) (Tropic.fork q6 11 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5)))) }) 0 q7 15 rfl rfl
     have q15 := Tropic.spot_intro q6 ({ base := 15, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q12) fun h => q13)) (Tropic.fork q6 3 (fun h => q10) (Tropic.fork q6 4 (fun h => q11)
                                           fun h => Ej 14))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 7 (fun h => Ej 50) fun h => q2)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
       Tropic.Step.cost q6 (Ej 12)) fun h => Ej 12) (Tropic.fork q6 11 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5)))) }) 1 q12 15 rfl rfl
     have q16 := XRTrop.val z.G (Scale.res z.G q2 * Obj.dim (base p).X)
     have q17 := Tropic.X.G.upper q6 (XRTrop.residue z.G) q12 q16 (@Eq.refl Bool true)
     have q19 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Scale.v payScale) (Scale.v z.G))
     have q21 := Tropic.checked q6 ({ base := 15, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q12) fun h => q13)) (Tropic.fork q6 3 (fun h => q10) (Tropic.fork q6 4 (fun h => q11)
                                        fun h => Ej 14))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 7 (fun h => Ej 50) fun h => q2)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
       Tropic.Step.cost q6 (Ej 12)) fun h => Ej 12) (Tropic.fork q6 11 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
     have q24 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v payScale) (Ej 12)) (Ej 14)) (Scale.v z.G))
     have q27 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 12) 14 rfl)
     have q28 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 12) (Ej 14) q7) (@Iff.refl _) q27
     let q29 := Tropic.Step.two q6
     have q30 := Tropic.spot_intro q6 ({ base := 15, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q12) fun h => q13)) (Tropic.fork q6 3 (fun h => q10) (Tropic.fork q6 4 (fun h => q11)
                                           fun h => Ej 14))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 7 (fun h => Ej 50) fun h => q2)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
       Tropic.Step.cost q6 (Ej 12)) fun h => Ej 12) (Tropic.fork q6 11 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5)))) }) 5 (Ej 14) 15 rfl rfl
     have q31 := Tropic.spot_intro q6 ({ base := 15, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q12) fun h => q13)) (Tropic.fork q6 3 (fun h => q10) (Tropic.fork q6 4 (fun h => q11)
                                           fun h => Ej 14))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 7 (fun h => Ej 50) fun h => q2)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
       Tropic.Step.cost q6 (Ej 12)) fun h => Ej 12) (Tropic.fork q6 11 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5)))) }) 6 (Tropic.Step.cost q6 (Ej 14)) 15 rfl rfl
     have q32 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v payScale) (Ej 12)) (Ej 14)) (Scale.v z.G))
     have q33 := Tropic.Mag.weak _ _ _ q29 _ _ q30 _ _ q31 (Tropic.Step.cost_lb q6 (Ej 14)) (Tropic.Step.cmp_z _ _ _ _ q28) q32
     have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 6 _ 15 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ (@Tropic.Mag.leftMark q6 _ _ _ q24))) _ q33
     have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q14)) _ q34
     have q36 := Tropic.checked q6 ({ base := 15, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q12) fun h => q13)) (Tropic.fork q6 3 (fun h => q10) (Tropic.fork q6 4 (fun h => q11)
                                        fun h => Ej 14))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 7 (fun h => Ej 50) fun h => q2)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
       Tropic.Step.cost q6 (Ej 12)) fun h => Ej 12) (Tropic.fork q6 11 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 5))))))) 15 rfl rfl
     have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q30 q28 q9 _ q35 q36
     have q38 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 50 rfl)
     have q39 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 14) (Ej 50) q7) (@Iff.refl _) q38
     have q40 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 7 _ 15 rfl rfl) _ _ q14 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.rightMark _ _ _ _ q24)
     have q41 := Tropic.spot_intro q6 ({ base := 15, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q12) fun h => q13)) (Tropic.fork q6 3 (fun h => q10) (Tropic.fork q6 4 (fun h => q11)
                                           fun h => Ej 14))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 7 (fun h => Ej 50) fun h => q2)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
       Tropic.Step.cost q6 (Ej 12)) fun h => Ej 12) (Tropic.fork q6 11 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5)))) }) 7 (Ej 50) 15 rfl rfl
     have q42 := Tropic.checked q6 ({ base := 15, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q12) fun h => q13)) (Tropic.fork q6 3 (fun h => q10) (Tropic.fork q6 4 (fun h => q11)
                                        fun h => Ej 14))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 7 (fun h => Ej 50) fun h => q2)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
       Tropic.Step.cost q6 (Ej 12)) fun h => Ej 12) (Tropic.fork q6 11 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) 15 rfl rfl
     have q43 := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q41 q39 q9 _ q40 q42
     have q45 := Tropic.spot_intro q6 ({ base := 15, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q12) fun h => q13)) (Tropic.fork q6 3 (fun h => q10) (Tropic.fork q6 4 (fun h => q11)
                                           fun h => Ej 14))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 7 (fun h => Ej 50) fun h => q2)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
       Tropic.Step.cost q6 (Ej 12)) fun h => Ej 12) (Tropic.fork q6 11 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5)))) }) 9 (Tropic.Step.cost q6 (Ej 12)) 15 rfl rfl
     have q46 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 _ _ _ (@Tropic.Mag.leftMark q6 _ _ _ q24))
     have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q14)) _ (Tropic.Mag.marked _ _ _ _ _ q45 q46)
     have q48 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 12 rfl)
     have q49 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 5) (Ej 12) q7) (@Iff.refl _) q48
     have q50 := Tropic.Mag.weak _ _ _ q29 _ _ (@Tropic.spot_intro q6 _ 10 _ 15 rfl rfl) _ _ q45 (Tropic.Step.cost_lb q6 (Ej 12)) (Tropic.Step.cmp_z _ _ _ _ q49) q32
     have q54 := fun (q52 : Tropic.Good q6 false false q11) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) (Scale.R.val (Obj.dim p.V))) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11)
       (@Iff.mp _ _ (@RTrop.lt _ _ _) (@And.left _ _ (@tape_size z qi1 m p))) (Tropic.Step.of_zero q6 q11 true q52)
     have q57 := fun (q55 : ¬Tropic.Good q6 true false q11) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) (Scale.R.val (Obj.dim p.V))) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11)
       (@Iff.mp _ _ (@RTrop.lt _ _ _) (@And.left _ _ (@tape_size z qi1 m p))) (Tropic.Step.sign_cover _ _ q55)
     let q58 := Tropic.Op.mul q6 q11 q2
     have q59 := Tropic.Step.prod_sign q6 q11 q2 q58 (@Eq.refl (Hy ℝ) q58) false false (Classical.byContradiction q57) (trop_hnatCast (hcard I))
     have q60 := @hnatCast_le _ _ _ Real.instIsStrictOrderedRing (hcard I) (EjN 12)
     have q61 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q2 (hnatCast (EjN 12)))) (Tropic.Op.leSub q6 q2 (hnatCast (EjN 12))) (cast (Eq.symm (propext q60)) hI)
     have q62 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (hnatCast (EjN 12)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q63 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
     have q64 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q63
     have q65 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q62 q64
     have q66 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q2 (hnatCast (EjN 12))) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.atom q6 (hnatCast (EjN 12))) q65
     have q67 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q68 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
     have q69 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q67 q62 q68
     have q70 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q66 q61) q69
     have q71 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 12) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q72 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (hnatCast (EjN 12)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6))))
     have q73 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q71 q72
     have q74 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (hnatCast (EjN 12)) (Ej 12)) (Tropic.X.NF.atom q6 (hnatCast (EjN 12))) (Tropic.X.NF.atom q6 (Ej 12)) q73
     have q75 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 (hnatCast (EjN 12)) (Ej 12))) (Tropic.Op.eqSub q6 (hnatCast (EjN 12)) (Ej 12)) (EjN_cast 12)
     have q76 := Tropic.X.D.good _ _ q2 _ _ _ q74 (Tropic.Step.of_zero _ _ true q75)
     have q77 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (hnatCast (EjN 12)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q78 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q71 q77 q68
     have q79 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 12) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q81 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (hnatCast (EjN 12)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q6))))
     have q82 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q71 q81
     have q84 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q85 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q77 q84
     have q86 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q92 := Tropic.spot_intro q6 ({ base := 15, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q12) fun h => q13)) (Tropic.fork q6 3 (fun h => q10) (Tropic.fork q6 4 (fun h => q11)
                                           fun h => Ej 14))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 7 (fun h => Ej 50) fun h => q2)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
       Tropic.Step.cost q6 (Ej 12)) fun h => Ej 12) (Tropic.fork q6 11 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5)))) }) 8 q2 15 rfl rfl
     have q93 := Tropic.spot_intro q6 ({ base := 15, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q12) fun h => q13)) (Tropic.fork q6 3 (fun h => q10) (Tropic.fork q6 4 (fun h => q11)
                                           fun h => Ej 14))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 7 (fun h => Ej 50) fun h => q2)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
       Tropic.Step.cost q6 (Ej 12)) fun h => Ej 12) (Tropic.fork q6 11 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5)))) }) 10 (Ej 12) 15 rfl rfl
     have q103 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 0) (Ej 5)) (Ej 12)) (Scale.v payScale))
     have q104 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q103)
     have q105 := Tropic.spot_intro q6 ({ base := 15, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q12) fun h => q13)) (Tropic.fork q6 3 (fun h => q10) (Tropic.fork q6 4 (fun h =>
                                            q11) fun h => Ej 14))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 7 (fun h => Ej 50) fun h => q2)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
       Tropic.Step.cost q6 (Ej 12)) fun h => Ej 12) (Tropic.fork q6 11 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5)))) }) 12 (Tropic.Step.cost q6 (Ej 5)) 15 rfl rfl
     have q106 := Tropic.Mag.marked _ _ _ _ _ q105 (Tropic.Mag.rightMark _ _ _ _ q104)
     have q107 := Tropic.Mag.plus _ _ _ _ q106 _ (@Tropic.Mag.weak q6 _ _ q29 _ _ (@Tropic.spot_intro q6 _ 11 _ 15 rfl rfl) _ _ q105 (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.twoMark q6 _))
     have q108 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q14)) _ q107
     have q109 := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q6 _ 11 _ 15 rfl rfl) q8 q9 _ q108 (@Tropic.checked q6 _ _ 15 rfl (@Eq.refl Bool true))
     have q110 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q14)) _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ q45 (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q103))) _
       (@Tropic.Mag.weak q6 _ _ q29 _ _ q93 _ _ q45 (Tropic.Step.cost_lb q6 (Ej 12)) (Tropic.Step.cmp_z _ _ _ _ q49) (@Tropic.Mag.twoMark q6 _)))
     have q111 := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q93 q49 q9 _ q110 (@Tropic.checked q6 _ _ 15 rfl (@Eq.refl Bool true))
     have q112 := Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q30 q28 q9 _ (@Tropic.Mag.weak q6 _ _ _ _ _ q30 q7 _ q14 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q28) (@Tropic.Mag.rightMark q6 _ _ _ q103))
       (@Tropic.checked q6 _ _ 15 rfl (@Eq.refl Bool true))
     have q113 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q109 q111) q112
     have q114 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ _ _ q11 _ (@Tropic.spot_intro q6 _ 4 q11 15 rfl rfl) q7 _ q14 (@Seat.Rated.mass z qi1 m p _ (@base_rated z qi1 m p)) q54 (@Tropic.Mag.rightMark q6 _ _ _ q103)) _
       (@Tropic.Mag.marked q6 _ _ _ _ q45 (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q103)))
     have q126 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 0) (Ej 5)) (Ej 12)) (Scale.v payScale))
     have q134 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q63
     have q135 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q136 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q135 q134
     have q137 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q2 q10) (Tropic.X.NF.atom q6 q2) (Tropic.X.NF.atom q6 q10) q136
     have q139 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q135 q67 q68
     have q140 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     have q141 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q67 q140
     have q147 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Scale.v payScale) (Scale.v z.G)) _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q14))
     have q154 := fun (q1 : ¬Scale.Mod payScale (Scale.R.val (Scale.res z.G q2 * Obj.dim (base p).X))) => have q18 := (Tropic.Step.cmp_z q6 (Scale.v payScale) q12 q7 q1 :); have q20 := (Tropic.Mag.weak q6
       ({ base := 15, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q12) fun h => q13)) (Tropic.fork q6 3 (fun h => q10) (Tropic.fork q6 4 (fun h => q11) fun h => Ej 14)))
            (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 7 (fun h => Ej 50) fun h => q2)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Tropic.Step.cost q6 (Ej 12)) fun h => Ej 12)
       (Tropic.fork q6 11 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5)))) }) (Tropic.Mag.join q6 (Scale.v payScale) (Scale.v z.G)) (Scale.v z.G) q12 (Tropic.Pack.spot (Nat.pow 15 1)) q15 q7 (Tropic.Pack.spot
       (Nat.pow 15 0)) q14 q17 q18 (Tropic.Mag.rightMark _ _ _ _ q19) :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q15 q1 q9 _ q20 q21 :); have q25 := (Tropic.Mag.weak q6
       ({ base := 15, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q12) fun h => q13)) (Tropic.fork q6 3 (fun h => q10) (Tropic.fork q6 4 (fun h => q11) fun h => Ej 14)))
            (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 (Ej 14)) (Tropic.fork q6 7 (fun h => Ej 50) fun h => q2)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Tropic.Step.cost q6 (Ej 12)) fun h => Ej 12)
       (Tropic.fork q6 11 (fun h => Ej 5) fun h => Tropic.Step.cost q6 (Ej 5)))) }) (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v payScale) (Ej 12)) (Ej 14)) (Scale.v z.G)) (Scale.v z.G) q12 (Tropic.Pack.spot
       (Nat.pow 15 1)) q15 q7 (Tropic.Pack.spot (Nat.pow 15 0)) q14 q17 q18 (Tropic.Mag.rightMark _ _ _ _ q24) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q15 q1 q9 _ q25 q21 :); have q44 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q26 q37) q43 :); have q98 := (fun (q23 : ¬Tropic.Cmp q6 (Scale.v z.G) q2 q7) => have q90 := (fun (q51 : ¬Tropic.Promo q6 true q2 (Ej 12)) => have q80 := (Tropic.X.D.negate _ _ _ _ _
       (@Tropic.X.D.lack q6 q2 _ _ _ (Tropic.X.NF.atom q6 (Ej 12)) q51) q79 :); have q83 := (Tropic.X.D.plus _ _ _ _ _ _ q80 (Tropic.X.D.negate _ _ _ _ _ q76 q78) q82 :); have q87 := (Tropic.X.D.doneNeg _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q70 q83 q85) (Tropic.X.NF.atom q6 q2) q86 :); have q88 := (Tropic.Step.prod_sign _ _ _ q58 rfl _ _ (Classical.byContradiction q57) q87 :); (Tropic.Step.prod_nz q6 q11 q2 q58 (@Eq.refl (Hy ℝ) q58) q54
       (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Step.sign_zero _ _ q59 q88) :) :); have q91 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q90) :); have q94 := (Tropic.Mag.weak _ _ _ q29 _ _ q92 _ _ q93 q91
       (Tropic.Step.cmp_z _ _ _ _ q23) q32 :); have q95 := (Tropic.Mag.plus _ _ _ _ q47 _ (Tropic.Mag.plus _ _ _ _ q50 _ q94) :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (@Tropic.spot_intro q6 _ 8 q2 15 rfl rfl) q23 q9 _ q95
       (@Tropic.checked q6 _ _ 15 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q96) :) :); have q99 := (Tropic.Op.impApp _ _ (@Scale.res_approx z.G q2) (Classical.byContradiction q98) :);
       have q100 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.G) q7 q13) (@Iff.refl _) q99 :); have q115 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofMul q6 _ q10 _ (@Tropic.spot_intro q6 _ 3 q10 15 rfl rfl) q11 _
       (@Tropic.spot_intro q6 _ 4 q11 15 rfl rfl) q12 _ q15 rfl q18)) _ q114 :); have q119 := (fun (q117 : Tropic.Good q6 false false q10) => Tropic.Step.cmp_z q6 (Scale.v payScale) q12 q7 q1
       (Tropic.Step.prod_left q6 q10 q11 q12 rfl q117) :); have q132 := (fun (q102 : Tropic.Cmp q6 q29 q10 q2) => have q124 := (fun (q116 : ¬Tropic.Promo q6 true q2 (Ej 12)) => have q120 := (Tropic.X.D.plus _ _ _ _ _ _ q70
       (@Tropic.X.D.plus q6 _ q2 _ _ _ (@Tropic.X.D.negate q6 _ q2 _ _ (@Tropic.X.D.lack q6 q2 _ _ _ (Tropic.X.NF.atom q6 (Ej 12)) q116) q79) (Tropic.X.D.negate _ _ _ _ _ q76 q78) q82) q85 :); have q121 := (Tropic.X.D.doneNeg _ _ _ _ _ q120
       (Tropic.X.NF.atom q6 q2) q86 :); have q122 := (Tropic.Step.prod_sign _ _ _ q58 rfl _ _ (Classical.byContradiction q57) q121 :); (Tropic.Step.prod_nz q6 q11 q2 q58 (@Eq.refl (Hy ℝ) q58) q54 (Tropic.Step.cmp_link _ _ _ _ q102 q119)
       (Tropic.Step.sign_zero _ _ q59 q122) :) :); have q125 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q124) :); have q127 := (Tropic.Mag.weak _ _ _ q29 _ _ q92 _ _ q93 q125
       (Tropic.Step.cmp_link _ _ _ _ q102 q119) q126 :); have q128 := (Tropic.Mag.plus _ _ _ _ q127 _ (@Tropic.Mag.weak q6 _ _ q29 q10 _ (@Tropic.spot_intro q6 _ 3 q10 15 rfl rfl) q2 _ q92 q102 q119 q126) :);
       have q129 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ _ q29 _ _ q93 _ _ q45 (Tropic.Step.cost_lb q6 (Ej 12)) (Tropic.Step.cmp_z _ _ _ _ q49) (@Tropic.Mag.twoMark q6 _)) _ q128 :);
       have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q15 q1 q9 _ (Tropic.Mag.plus _ _ _ _ q115 _ q129) (@Tropic.checked q6 _ _ 15 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q113 q130) :) :);
       have q133 := (Tropic.X.D.small q6 false q10 false q2 q63 (Tropic.X.NF.atom q6 q2) q132 :); have q145 := (fun (q101 : ¬Tropic.Cmp q6 q29 q10 q13) => have q138 := (Tropic.X.D.small q6 false q10 true q13 (@Cash.Proof.node (Hy ℝ)
       (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) q63) q137 q101 :);
       have q142 := (Tropic.X.D.plus _ _ _ _ _ _ q133 (Tropic.X.D.negate _ _ _ _ _ q138 q139) q141 :); have q143 := (Tropic.X.D.donePos _ _ _ _ q142 (Tropic.X.NF.atom q6 q10) :); (Tropic.Step.cmp_z q6 (Scale.v payScale) q12 q7 q1
       (Tropic.Step.prod_left q6 q10 q11 q12 rfl q143) :) :); have q146 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q145) q119 :); have q148 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Scale.v payScale) (Scale.v z.G)) _
       (@Tropic.Mag.ofMul q6 _ q10 _ (@Tropic.spot_intro q6 _ 3 q10 15 rfl rfl) q11 _ (@Tropic.spot_intro q6 _ 4 q11 15 rfl rfl) q12 _ q15 rfl q18) :); have q149 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ _ _ q11 _
       (@Tropic.spot_intro q6 _ 4 q11 15 rfl rfl) q7 _ q14 (@Seat.Rated.mass z qi1 m p _ (@base_rated z qi1 m p)) q54 (@Tropic.Mag.leftMark q6 _ _ _ q19)) _ (@Tropic.Mag.weak q6 _ _ q29 q10 _ (@Tropic.spot_intro q6 _ 3 q10 15 rfl rfl) q13 _
       (@Tropic.spot_intro q6 _ 2 q13 15 rfl rfl) (Classical.byContradiction q145) q119 (@Tropic.Mag.twoMark q6 _)) :); have q150 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q6 _ _ _ q7 _ q14 q12 _ q15 q1 q9) _ q149 :);
       have q151 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q147 _ q148) _ q150 :); have q152 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 2 q13 15 rfl rfl) _ _ q14 q100 q146 _ q151 (@Tropic.checked q6 _ _ 15 rfl
       (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q22 q152) :)
     exact Classical.byContradiction q154)
  cap j := by
    rw [deck,Seat.pow_price_top,Seat.pow_mass,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (p.base_rated.cap j) (by (set_option backward.isDefEq.respectTransparency false in
                                                              rename_i qi1 qi2
                                                              let q2 := Scale.res z.G (hnatCast (hcard I))
                                                              have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                              let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                              have q6 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 50) (Tropic.Step.one q5)) (@Iff.refl _) q3
                                                              have q7 := Tropic.Step.cmp_link q5 (Scale.v z.G) (Ej 50) (Tropic.Step.one q5) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                              let q8 := Scale.R.val q2
                                                              let q9 := hnatCast (hcard I) - q8
                                                              have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Ej 50) (Tropic.fork q5 2 (fun h => q9) fun h =>
                                                                q8) }) 0 (Tropic.Step.one q5) 7 rfl rfl
                                                              have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Ej 50) (Tropic.fork q5 2 (fun h => q9) fun h =>
                                                                q8) }) 1 (Ej 50) 7 rfl rfl
                                                              have q12 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Ej 0) (Scale.v z.G))
                                                              have q13 := Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q10 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q6) (Tropic.Mag.rightMark _ _ _ _ q12)
                                                              have q14 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Ej 50) (Tropic.fork q5 2 (fun h => q9) fun h =>
                                                                q8) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                                              have q15 := Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q6 q7 _ q13 q14
                                                              have q17 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                                                (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                              have q18 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast
                                                                (hcard I)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                              have q19 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q17 q18
                                                              have q20 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (hnatCast (hcard I)) q8) (Tropic.X.NF.atom q5 (hnatCast (hcard I))) (Tropic.X.NF.atom q5 q8) q19
                                                              have q22 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast (hcard I)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                                (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                              have q23 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                                                              have q24 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q17 q22 q23
                                                              have q25 := Tropic.X.D.good q5 true q8 false (hnatCast (hcard I)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5)
                                                                (hnatCast (hcard I)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 (hnatCast (hcard I))) (trop_hnatCast (hcard I))
                                                              have q26 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q8
                                                                (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                              have q27 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q22 q26
                                                              have q40 := fun (q1 : ¬0 ≤ q2) => have q31 := (fun (q16 : ¬Tropic.Promo q5 true q8 q9) => have q21 := (Tropic.X.D.lack q5 q8 true q9 (@Cash.Proof.node (Hy ℝ)
                                                                (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                                (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast (hcard I)) (nat_lit 1)
                                                                (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) q20 q16 :); have q28 := (Tropic.X.D.plus _ _ _ _ _ _ q25 (Tropic.X.D.negate _ _ _ _ _ q21 q24) q27 :);
                                                                have q29 := (Tropic.X.D.donePos _ _ _ _ q28 (Tropic.X.NF.atom q5 q8) :); have q30 := (@Iff.mpr _ (Tropic.Good q5 true false q8) (@RTrop.le z.G 0 q2) q29 :); (q1 q30 :) :);
                                                                have q32 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31) :); have q35 := (fun (q33 : Tropic.Good q5 false false q8) => have q34 := (@Iff.mpr _
                                                                (Tropic.Good q5 true false q8) (@RTrop.le z.G 0 q2) (Tropic.Step.of_zero q5 q8 false q33) :); (q1 q34 :) :); have q36 := (Tropic.Step.cmp_link _
                                                                (Tropic.Step.two q5) _ _ q32 q35 :); have q37 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ _ _ q10 q8 _ (@Tropic.spot_intro q5 _ 3 q8 7 rfl rfl)
                                                                (@Tropic.X.G.lower q5 _ q8 (@XRTrop.val _ q2) rfl q35) q7 (Tropic.Mag.rightMark _ _ _ _ q12)) _ (@Tropic.Mag.weak q5 _ _ _ q8 _ (@Tropic.spot_intro q5 _ 3 q8 7 rfl rfl) q9 _
                                                                (@Tropic.spot_intro q5 _ 2 q9 7 rfl rfl) q32 q35 (@Tropic.Mag.twoMark q5 _)) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 2 q9 7 rfl rfl) _ _ q10
                                                                (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx _ _) (@Scale.small_mod _ I qi2))) q36 _ q37 (@Tropic.checked q5 _ _ 7 rfl rfl) :);
                                                                (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q15 q38) :)
                                                              exact Classical.byContradiction q40))
  mono j := Seat.mono_of_embed (Embed.by_hcard p.base hI).some j
