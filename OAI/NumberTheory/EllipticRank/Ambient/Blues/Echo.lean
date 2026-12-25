-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Amplifier
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.LinePress

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
namespace Run
variable (z : Run)

/-- Playing Pin. -/
abbrev Note := z.C.Pin ⊤ z.String

namespace Bench
variable {z} (b : z.Bench)

open scoped Classical in
/-- Any available mild reading of the pin. -/
def read (a : z.Note) : z.Via b.R z.String :=
  if h : ∃ f, b.Mild f ∧ z.C.act f b.a = a then h.choose else 0

lemma read_spec {f} (h : b.Mild f) :
    b.Mild (b.read (z.C.act f b.a)) ∧ z.C.act (b.read (z.C.act f b.a)) b.a = z.C.act f b.a :=
  by
    have ex : ∃ g, b.Mild g ∧ z.C.act g b.a = z.C.act f b.a := ⟨f,h,rfl⟩
    rw [read,dif_pos ex]
    exact ex.choose_spec

variable [PrismAPI]

/-- Color reading at a string pin. Read it with a mild listener if possible,
 taking the class in `Dye`. On axis pins (in range) we'll have listeners for sufficiently
 high benches (`axis_read`, `short_cube`), forcing this reading (`echo_spec`). -/
def echo (s : Slot) (a : z.Note) : b.Dye s :=
  b.paint s (b.dye (b.read a))

@[simp]
lemma echo_zero (s) : b.echo s 0 = 0 := by
  rw [echo,paint_zero]
  apply b.dye_soaked
  unfold read; split
  · next h => exact h.choose_spec.2
  · exact HX.act_zero_map _

lemma echo_mono {s t : Slot} (le : t ≤ s) {a a'}
    (h : b.echo s a = b.echo s a') : b.echo t a = b.echo t a' :=
  b.paint_eq.mpr (b.soaked_mono le (b.paint_eq.mp h))

lemma echo_tint_mono {s t : Slot} (le : t ≤ s) {a a' A}
    (h : b.echo s a' = b.tint s A (b.echo s a)) :
    b.echo t a' = b.tint t A (b.echo t a) := by
  simp only [echo,tint_paint,paint_eq] at h ⊢
  exact b.soaked_mono le h

variable [z.toPlayhouse.OffBook]

lemma echo_spec (s) {f} (h : b.Mild f) :
    b.echo s (z.C.act f b.a) = b.paint s (b.dye f) :=
  b.paint_match _ (b.read_spec h).1 h (b.read_spec h).2

lemma echo_diff (s) {f g} (h : b.Short f) (k : b.Short g) :
    b.echo s (z.C.act f b.a - z.C.act g b.a) =
      b.echo s (z.C.act f b.a) - b.echo s (z.C.act g b.a) := by
  obtain ⟨d,e⟩ := b.tight_diff (by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                    let q5 : (Hy ℝ) := hnatCast (Playhouse.n z.toPlayhouse)
                                    let q6 := Playhouse.master z.toPlayhouse * q5
                                    have q7 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 0 (fun h => 5 * loud z) (Tropic.fork q4 1 (fun h => q6) fun h => Tropic.Op.sub q4 q6 (5 * loud z)) }) 0 (5 * loud z) 15 rfl rfl
                                    have q8 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 0 (fun h => 5 * loud z) (Tropic.fork q4 1 (fun h => q6) fun h => Tropic.Op.sub q4 q6 (5 * loud z)) }) 1 q6 15 rfl rfl
                                    have q9 := Tropic.Op.scaleMul q4 5 q6 (5 * loud z) 1 5 rfl (Tropic.Op.castRow q4 5)
                                    have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 15 rfl rfl) _ _ q7 q6 _ q8 (@Tropic.Op.subRow q4 q6 _))
                                    have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ q7 _ _ q8 _ _ q9) _ q10
                                    have q15 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 0 (fun h => 5 * loud z) (Tropic.fork q4 1 (fun h => q6) fun h => Tropic.Op.sub q4 q6 (5 * loud z)) }) 2 (Tropic.Op.sub q4 q6
                                      (5 * loud z)) 15 rfl rfl
                                    let q20 := Playhouse.bar z.toPlayhouse ^ 2
                                    have q22 := fun (q19 : Tropic.Good q4 false false q20) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))) (@Iff.mp _ _
                                      (@Tropic.Step.pow_zero_link q4 _ q20 1 rfl) q19)
                                    have q23 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (Playhouse.high z.toPlayhouse).G) q5 (hnatCast (Playhouse.high z.toPlayhouse).T ^ 4)) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
                                    have q26 := fun (q24 : ¬Tropic.Good q4 true false q5) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast (Playhouse.high z.toPlayhouse).n) 0) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4
                                      (Tropic.Step.zero q4) q5) (@And.left _ _ (@Settings.on_n _)) (Tropic.Step.sign_cover _ _ q24)
                                    have q27 := Tropic.Step.prod_sign q4 q20 q5 q6 rfl false false (@Tropic.Step.pow_even q4 _ q20 1 rfl) (Classical.byContradiction q26)
                                    have q29 := fun (q18 : Tropic.Good q4 true true q6) => Tropic.Step.prod_nz q4 q20 q5 q6 rfl q22 (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Step.sign_zero _ _ q27 q18)
                                    have q31 := fun (q1 : ¬loud z ≤ 5 * loud z) => have q14 := (fun (q12 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q6 (5 * loud z))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q6 _)
                                      (@Tropic.Step.sign_cover q4 _ q12)) :); have q16 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q15 (Classical.byContradiction q14) :); have q17 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q11)
                                      (Tropic.Pack.spot (Nat.pow 15 2)) q16 :); (Tropic.Lin.finish q4 ({ base := 15, env := Tropic.fork q4 0 (fun h => 5 * loud z) (Tropic.fork q4 1 (fun h => q6) fun h => Tropic.Op.sub q4 q6
                                                                                   (5 * loud z)) }) true q6 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 5))) (Tropic.Pack.swap
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 2))) q17 3 (@Tropic.checked q4 _ _ 15 rfl rfl) q29 :)
                                    exact Classical.byContradiction q31)) h k
  rw [←HX.act_sub_map, b.echo_spec _ (b.mild h), b.echo_spec _ (b.mild k),
    b.echo_spec _ (b.tight_mono (by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := 5 * loud z
                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                     let q6 := (Playhouse.high z.toPlayhouse).toSettings
                                     let q7 : (Hy ℝ) := hnatCast q6.T
                                     let q8 := q7 ^ 4
                                     let q9 := Scale.v q6.G
                                     let q10 := Tropic.Step.one q5
                                     have q11 := @Iff.mp _ (¬Tropic.Cmp q5 q9 q7 q10) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q6))
                                     have q13 := fun (q3 : Tropic.Good q5 false false q8) => have q12 := (@Iff.mp (Tropic.Good q5 false false q8) (Tropic.Good q5 false false q7) (Tropic.Step.pow_zero_link q5 q7 q8 3 rfl) q3 :);
                                       (Tropic.Step.cmp_z _ _ _ _ q11 q12 :)
                                     let q14 : (Hy ℝ) := hnatCast (Playhouse.n z.toPlayhouse)
                                     let q15 := Playhouse.bar z.toPlayhouse ^ 2
                                     let q16 := Playhouse.master z.toPlayhouse * q14
                                     let q17 := Tropic.Op.sub q5 (loud z + 1) q2
                                     let q18 : (Tropic.Basis q5) := { base := 33, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q14) (Tropic.fork q5 2 (fun h => q10) (Tropic.fork q5 3 (fun h => q6.bar)
                                                                        fun h => q15))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q16) fun h => q7) (Tropic.fork q5 7 (fun h => loud z + 1) (Tropic.fork q5 8 (fun h => q2) fun h =>
                                       q17))) }
                                     have q19 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q18 2 q10 33 rfl rfl)
                                     have q20 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q9 _ q19) 5
                                     have q21 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q6.u) q6.bar q10) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q6))
                                     have q22 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q18 3 q6.bar 33 rfl rfl) _ _ (Tropic.spot_intro q5 q18 4 q15 33 rfl rfl) _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15) (Tropic.Step.cmp_z _ _ _ _ q21)
                                     have q23 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q22)
                                     have q26 := fun (q24 : Tropic.Good q5 false false q15) => Tropic.Step.cmp_z _ _ _ _ q21 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q15 1 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15)) q24)
                                     have q27 := @Iff.mp _ (¬Tropic.Cmp q5 q9 q14 q8) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q6))
                                     have q28 := Tropic.Step.prod_nz q5 q15 q14 q16 rfl q26 (Tropic.Step.cmp_z _ _ _ _ q27)
                                     have q29 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q18 4 q15 33 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q14 33 rfl rfl) _ _ (Tropic.spot_intro q5 q18 5 q16 33 rfl rfl) rfl q28
                                     have q30 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q29)
                                     have q31 := Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.plus _ _ _ _ q23 _ q30)
                                     have q32 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                     have q33 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 50) q10) (@Iff.refl _) q32
                                     have q34 := Tropic.Step.cmp_link q5 (Scale.v (EjS 50)) (Ej 50) q10 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q33)
                                     have q35 := Tropic.Mag.strong _ _ q9 _ _ _ (Tropic.spot_intro q5 q18 2 q10 33 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3 q6.bar 33 rfl rfl) q21 q34
                                     have q36 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q18 6 q7 33 rfl rfl) _ _ (Tropic.spot_intro q5 q18 0 q8 33 rfl rfl) _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q8) (Tropic.Step.cmp_z _ _ _ _ q11)
                                     have q37 := Tropic.Mag.negUnit q5 q18 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 6)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) q36
                                     have q38 := Tropic.Mag.times _ _ _ _ q35 2
                                     have q39 := Tropic.Mag.ofUnit q5 q18 q9 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 6)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))) q37
                                     have q41 := Tropic.spot_intro q5 q18 7 (loud z + 1) 33 rfl rfl
                                     have q42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q18 5 q16 33 rfl rfl) _ _ (Tropic.spot_intro q5 q18 2 q10 33 rfl rfl) _ _ q41 rfl
                                     have q43 := Tropic.Op.scaleMul q5 5 q16 q2 1 5 rfl (Tropic.Op.castRow q5 5)
                                     have q44 := Tropic.Lin.rscale q5 q18 q2 (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.spot_intro q5 q18 8 q2 33 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 33 5))
                                       (Tropic.spot_intro q5 q18 5 q16 33 rfl rfl) 1 5 q43
                                     have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q18 9 q17 33 rfl rfl) _ _ (Tropic.spot_intro q5 q18 8 q2 33 rfl rfl) _ _ q41 (Tropic.Op.subRow q5 (loud z + 1) q2)
                                     have q46 := Tropic.Lin.rzPlus _ _ _ q44 _ (Tropic.Lin.rzNeg _ _ _ q45)
                                     have q47 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q42 _ q46)
                                     have q57 := fun (q55 : ¬Tropic.Good q5 true false q14) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast q6.n) 0) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q14) (@And.left _ _
                                       (@Settings.on_n q6)) (Tropic.Step.sign_cover _ _ q55)
                                     have q58 := Tropic.Step.prod_sign q5 q15 q14 q16 rfl false false (@Tropic.Step.pow_even q5 _ q15 1 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15)) (Classical.byContradiction q57)
                                     have q60 := fun (q54 : Tropic.Good q5 true true q16) => Tropic.Step.prod_nz q5 q15 q14 q16 rfl q26 (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Step.sign_zero _ _ q58 q54)
                                     have q66 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 2)) 5) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 3)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 33 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))))))
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus
                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 6)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))))))) 33 rfl rfl
                                     have q68 := fun (q1 : ¬loud z + 1 ≤ q2) => have q51 := (fun (q49 : ¬Tropic.Good q5 true false q17) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q2) (@Tropic.Step.sign_cover q5 q17 q49)) :);
                                       have q52 := (Tropic.Lin.ofGood q5 q18 true q16 false q17 (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.spot_intro q5 q18 9 q17 33 rfl rfl) (Classical.byContradiction q51) :); have q62 := (fun
                                       (q40 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q16 q10) => have q48 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q18 2 q10 33 rfl rfl) q40 :);
                                       have q53 := (Tropic.Lin.plus q5 q18 true q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))) q48 (Tropic.Pack.spot (Nat.pow 33 9)) q52 :); (Tropic.Lin.finish q5 q18 true q16 true (Tropic.Pack.spot
                                       (Nat.pow 33 5)) (Tropic.spot_intro q5 q18 5 q16 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 2)))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                       (Nat.pow 33 5)) 5))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))))))
                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.spot (Nat.pow 33 9)))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q53) 3 (@Tropic.checked q5 q18 _ 33 rfl rfl) q60 :) :);
                                       have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 5 q16 33 rfl rfl) _ _ (Tropic.spot_intro q5 q18 2 q10 33 rfl rfl) (Classical.byContradiction q62) q28 (Tropic.Mag.twoMark q5 q9) :);
                                       have q64 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q18 q9 _ (@Tropic.Mag.strong q5 q18 q9 q9 q10 _ (Tropic.spot_intro q5 q18 2 q10 33 rfl rfl) q7 _
                                       (Tropic.spot_intro q5 q18 6 q7 33 rfl rfl) q11 q34) 4) _ q63 :); have q65 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q38 _ q39) _ q64 :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                       (Tropic.spot_intro q5 q18 0 q8 33 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q14 33 rfl rfl) q27 q13 _ (Tropic.Mag.plus _ _ _ _ q31 _ q65) q66 :); (Tropic.Mag.finish _ _ q67 :)
                                     exact Classical.byContradiction q68)) d), e, map_sub]

lemma echo_track (s) {x y A f} (ok : z.cfg.Pass x y A) (h : b.Short f) :
    b.echo s (z.C.act (z.base.track A) (z.C.act f b.a)) =
      b.tint s (z.cfg.vert A) (b.echo s (z.C.act f b.a)) := by
  obtain ⟨d,e⟩ := b.dye_track ok h
  rw [←HX.act_comp, b.echo_spec _ (b.mild h), b.echo_spec _ d, e, tint_paint]

end Bench

variable [PrismAPI] [z.toPlayhouse.OffBook]
open Filter

lemma axis_read {x} {a : z.Note} (ha : a ∈ₕ z.axis x) :
    ∀ᶠ b : z.Bench in atTop, ∃ g, z.Projects b.x (z.lot (z.cubeKey x)) g ∧
      z.C.act (z.pull.comp g) b.a = a := by
  obtain ⟨m,h,rfl⟩ := Zone.mem_image.mp ha
  filter_upwards [Bench.lot h] with b q
  obtain ⟨g,pr,e⟩ := q
  exact ⟨g,pr,by rw [HX.act_comp,e]⟩

variable {z} in
lemma Bench.short_cube (b : z.Bench) {x g} (hx : z.Size x)
    (pr : z.Projects b.x (z.lot (z.cubeKey x)) g) : b.Short (z.pull.comp g) :=
  b.short_spool pr (z.cube_print hx) (by rw [z.cube_width]; exact hx)

lemma axis_diff (s) {x} {a a' : z.Note} (hx : z.Size x) (ha : a ∈ₕ z.axis x)
    (ha' : a' ∈ₕ z.axis x) :
    ∀ᶠ b : z.Bench in atTop, b.echo s (a-a') = b.echo s a - b.echo s a' := by
  filter_upwards [z.axis_read ha, z.axis_read ha'] with b f g
  obtain ⟨_,f,rfl⟩ := f; obtain ⟨_,g,rfl⟩ := g
  exact b.echo_diff _ (b.short_cube hx f) (b.short_cube hx g)

lemma axis_plus (s) {x} {a a' : z.Note} (hx : z.Size x) (ha : a ∈ₕ z.axis x)
    (ha' : a' ∈ₕ z.axis x) :
    ∀ᶠ b : z.Bench in atTop, b.echo s (a+a') = b.echo s a + b.echo s a' := by
  filter_upwards [z.axis_diff s hx (Zone.add_mem _ ha ha') ha'] with b e
  rw [add_sub_cancel_right] at e
  exact (eq_sub_iff_add_eq.mp e).symm

lemma echo_track (s) {x y A} {a : z.Note} (ok : z.cfg.Pass x y A)
    (ha : a ∈ₕ z.axis x) :
    ∀ᶠ b : z.Bench in atTop, b.echo s (z.C.act (z.base.track A) a) =
      b.tint s (z.cfg.vert A) (b.echo s a) := by
  filter_upwards [z.axis_read ha] with b f
  obtain ⟨_,f,rfl⟩ := f
  exact b.echo_track _ ok (b.short_cube (z.width_size z.v ok.left) f)
