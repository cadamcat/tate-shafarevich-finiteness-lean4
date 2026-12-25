-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Ambient.Radio.Snow
public import OAI.NumberTheory.EllipticRank.Ambient.Radio.TransferColor
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Amplifier

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run.Session
open Filter
variable {z : Run} {p : HPrime} {o : Obs z.G} (b : z.Session p o)

/-- Just to use Blues' short and mild lines API on the identical production. -/
abbrev bench : z.Bench :=
  ⟨b.port,b.load,b.cued.toFeed,0,Zone.zero_mem _⟩

open Classical in
/-- Choose a mild reading when available. -/
def canes (x : z.Bit o) : z.Wand b.port :=
  if h : ∃ f, b.bench.Mild f ∧ b.pointsTo f = x then h.choose else 0

variable [PrismAPI]

def color (D : z.specimen p b.load) (x : z.Bit o) : z.cfg.yarn (z.cell D) :=
  z.wave D (b.canes x)

lemma color_earth (D) (x) : b.color D x ∈ₗ z.cfg.earth :=
  z.wave_earth ..

variable [z.toPlayhouse.OffBook] (hp : z.cfg.Has p)
include hp

lemma match_wave {f g} (h : b.bench.Mild f) (k : b.bench.Mild g)
    (e : b.pointsTo f = b.pointsTo g) :
    ∀ᶠ D in b.filter, z.wave D f - z.wave D g ∈ₗ z.cfg.sea := by
  have ew : b.pointsTo (f-g) = 0 := by rw [pointsTo,HX.act_sub_map]; exact sub_eq_zero.mpr e
  filter_upwards [b.wave_zero hp ew] with D hd
  rwa [← b.bench.wave_diff D (b.bench.tight_diff le_rfl h k).2]

lemma spec {f} (h : b.bench.Mild f) :
    ∀ᶠ D in b.filter, Same z.cfg.sea (b.color D (b.pointsTo f)) (z.wave D f) := by
  have a : ∃ g, b.bench.Mild g ∧ b.pointsTo g = b.pointsTo f := ⟨f,h,rfl⟩
  simp only [color,canes,dif_pos a]
  exact b.match_wave hp a.choose_spec.1 h a.choose_spec.2

lemma spec_diff {f g} (h : b.bench.Short f) (k : b.bench.Short g) :
    ∀ᶠ D in b.filter, Same z.cfg.sea (b.color D (b.pointsTo f - b.pointsTo g))
      (b.color D (b.pointsTo f) - b.color D (b.pointsTo g)) := by
  obtain ⟨d,e⟩ := b.bench.tight_diff (by (set_option backward.isDefEq.respectTransparency false in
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
                                          have q23 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (Playhouse.high z.toPlayhouse).G) q5 (hnatCast (Playhouse.high z.toPlayhouse).T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
                                          have q26 := fun (q24 : ¬Tropic.Good q4 true false q5) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast (Playhouse.high z.toPlayhouse).n) 0) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4
                                            (Tropic.Step.zero q4) q5) (@And.left _ _ (@Settings.on_n _)) (Tropic.Step.sign_cover _ _ q24)
                                          have q27 := Tropic.Step.prod_sign q4 q20 q5 q6 rfl false false (@Tropic.Step.pow_even q4 _ q20 1 rfl) (Classical.byContradiction q26)
                                          have q29 := fun (q18 : Tropic.Good q4 true true q6) => Tropic.Step.prod_nz q4 q20 q5 q6 rfl q22 (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Step.sign_zero _ _ q27 q18)
                                          have q31 := fun (q1 : ¬loud z ≤ 5 * loud z) => have q14 := (fun (q12 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q6 (5 * loud z))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q6 _)
                                            (@Tropic.Step.sign_cover q4 _ q12)) :); have q16 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q15 (Classical.byContradiction q14) :); have q17 := (Tropic.Lin.plus _ _ _ _ _
                                            (Tropic.Lin.ofZero _ _ true q6 _ q11) (Tropic.Pack.spot (Nat.pow 15 2)) q16 :);
                                            (Tropic.Lin.finish q4 ({ base := 15, env := Tropic.fork q4 0 (fun h => 5 * loud z) (Tropic.fork q4 1 (fun h => q6) fun h => Tropic.Op.sub q4 q6 (5 * loud z)) }) true q6 true (Tropic.Pack.spot
                                               (Nat.pow 15 1)) (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 1) (Tropic.Pack.swap
                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 5))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 2))) q17 3 (@Tropic.checked q4 _ _ 15 rfl rfl) q29 :)
                                          exact Classical.byContradiction q31)) h k
  filter_upwards [b.spec hp (b.bench.tight_mono (by (set_option backward.isDefEq.respectTransparency false in
                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                     let q5 := (Playhouse.high z.toPlayhouse).toSettings
                                                     let q6 := Scale.v q5.G
                                                     let q7 := Tropic.Step.one q4
                                                     have q8 := @Iff.mp _ (¬Tropic.Cmp q4 q6 (hnatCast q5.T) q7) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q5))
                                                     have q10 := fun (q2 : (Tropic.Good q4 false false (hnatCast q5.T ^ 4) :)) => have q9 := (@Iff.mp (Tropic.Good q4 false false (hnatCast q5.T ^ 4) :) (Tropic.Good q4 false false
                                                       (hnatCast q5.T)) (@Tropic.Step.pow_zero_link q4 _ _ 3 rfl) q2 :); (Tropic.Step.cmp_z _ _ _ _ q8 q9 :)
                                                     let q11 : (Hy ℝ) := hnatCast (Playhouse.n z.toPlayhouse)
                                                     let q12 := Playhouse.bar z.toPlayhouse ^ 2
                                                     let q13 := Playhouse.master z.toPlayhouse * q11
                                                     have q14 := Tropic.spot_intro q4 (({ base := 33, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hnatCast q5.T ^ 4) fun h => q11) (Tropic.fork q4 2 (fun h => q7)
                                                                                            (Tropic.fork q4 3 (fun h => q5.bar) fun h => q12))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q13) fun h => hnatCast q5.T) (Tropic.fork q4 7
                                                       (fun h => loud z + 1) (Tropic.fork q4 8 (fun h => 5 * loud z) fun h => Tropic.Op.sub q4 (loud z + 1) (5 * loud z)))) } : (Tropic.Basis q4)) :) 2 q7 33 rfl rfl
                                                     have q15 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.ofOne _ _ _ q14)
                                                     have q16 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q5.u) q5.bar q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q5))
                                                     have q17 := Tropic.spot_intro q4 (({ base := 33, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hnatCast q5.T ^ 4) fun h => q11) (Tropic.fork q4 2 (fun h => q7)
                                                                                            (Tropic.fork q4 3 (fun h => q5.bar) fun h => q12))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q13) fun h => hnatCast q5.T) (Tropic.fork q4 7
                                                       (fun h => loud z + 1) (Tropic.fork q4 8 (fun h => 5 * loud z) fun h => Tropic.Op.sub q4 (loud z + 1) (5 * loud z)))) } : (Tropic.Basis q4)) :) 3 q5.bar 33 rfl rfl
                                                     have q18 := Tropic.spot_intro q4 (({ base := 33, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hnatCast q5.T ^ 4) fun h => q11) (Tropic.fork q4 2 (fun h => q7)
                                                                                            (Tropic.fork q4 3 (fun h => q5.bar) fun h => q12))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q13) fun h => hnatCast q5.T) (Tropic.fork q4 7
                                                       (fun h => loud z + 1) (Tropic.fork q4 8 (fun h => 5 * loud z) fun h => Tropic.Op.sub q4 (loud z + 1) (5 * loud z)))) } : (Tropic.Basis q4)) :) 4 q12 33 rfl rfl
                                                     have q19 := Tropic.Mag.ofPow _ _ _ _ q17 _ _ q18 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q12) (Tropic.Step.cmp_z _ _ _ _ q16)
                                                     have q20 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q19)
                                                     have q23 := fun (q21 : Tropic.Good q4 false false q12) => Tropic.Step.cmp_z _ _ _ _ q16 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q12 1 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q12)) q21)
                                                     have q24 := @Iff.mp _ (¬Tropic.Cmp q4 q6 q11 (hnatCast q5.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q5))
                                                     have q25 := Tropic.Step.prod_nz q4 q12 q11 q13 rfl q23 (Tropic.Step.cmp_z _ _ _ _ q24)
                                                     have q26 := Tropic.Mag.ofMul _ _ _ _ q18 _ _ (@Tropic.spot_intro q4 _ 1 q11 33 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 5 q13 33 rfl rfl) rfl q25
                                                     have q27 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q26)
                                                     have q28 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q15 5) _ (Tropic.Mag.plus _ _ _ _ q20 _ q27)
                                                     have q29 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                                     have q30 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 50) q7) (@Iff.refl _) q29
                                                     have q31 := Tropic.Step.cmp_link q4 (Scale.v (EjS 50)) (Ej 50) q7 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q30)
                                                     have q32 := Tropic.Mag.strong _ _ q6 _ _ _ q14 _ _ q17 q16 q31
                                                     have q33 := Tropic.spot_intro q4 (({ base := 33, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hnatCast q5.T ^ 4) fun h => q11) (Tropic.fork q4 2 (fun h => q7)
                                                                                            (Tropic.fork q4 3 (fun h => q5.bar) fun h => q12))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q13) fun h => hnatCast q5.T) (Tropic.fork q4 7
                                                       (fun h => loud z + 1) (Tropic.fork q4 8 (fun h => 5 * loud z) fun h => Tropic.Op.sub q4 (loud z + 1) (5 * loud z)))) } : (Tropic.Basis q4)) :) 6 (hnatCast q5.T) 33 rfl rfl
                                                     have q34 := Tropic.spot_intro q4 (({ base := 33, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hnatCast q5.T ^ 4) fun h => q11) (Tropic.fork q4 2 (fun h => q7)
                                                                                            (Tropic.fork q4 3 (fun h => q5.bar) fun h => q12))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q13) fun h => hnatCast q5.T) (Tropic.fork q4 7
                                                       (fun h => loud z + 1) (Tropic.fork q4 8 (fun h => 5 * loud z) fun h => Tropic.Op.sub q4 (loud z + 1) (5 * loud z)))) } : (Tropic.Basis q4)) :) 0 ((hnatCast q5.T ^ 4 : (NSA.Obj.El
                                                       (fixed ℝ))) :) 33 rfl rfl
                                                     have q35 := @Eq.refl (NSA.Obj.El (fixed ℝ)) ((hnatCast q5.T ^ 4 : (NSA.Obj.El (fixed ℝ))) :)
                                                     have q36 := Tropic.Mag.ofPow _ _ _ _ q33 _ _ q34 _ q35 (Tropic.Step.cmp_z _ _ _ _ q8)
                                                     have q37 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q36)
                                                     have q38 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q32 2) _ q37
                                                     have q40 := Tropic.Op.scaleMul q4 5 q13 (5 * loud z) 1 5 rfl (Tropic.Op.castRow q4 5)
                                                     have q41 := Tropic.spot_intro q4 (({ base := 33, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hnatCast q5.T ^ 4) fun h => q11) (Tropic.fork q4 2 (fun h => q7)
                                                                                            (Tropic.fork q4 3 (fun h => q5.bar) fun h => q12))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q13) fun h => hnatCast q5.T) (Tropic.fork q4 7
                                                       (fun h => loud z + 1) (Tropic.fork q4 8 (fun h => 5 * loud z) fun h => Tropic.Op.sub q4 (loud z + 1) (5 * loud z)))) } : (Tropic.Basis q4)) :) 8 (5 * loud z) 33 rfl rfl
                                                     have q42 := Tropic.spot_intro q4 (({ base := 33, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hnatCast q5.T ^ 4) fun h => q11) (Tropic.fork q4 2 (fun h => q7)
                                                                                            (Tropic.fork q4 3 (fun h => q5.bar) fun h => q12))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q13) fun h => hnatCast q5.T) (Tropic.fork q4 7
                                                       (fun h => loud z + 1) (Tropic.fork q4 8 (fun h => 5 * loud z) fun h => Tropic.Op.sub q4 (loud z + 1) (5 * loud z)))) } : (Tropic.Basis q4)) :) 5 q13 33 rfl rfl
                                                     have q43 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 9 _ 33 rfl rfl) _ _ q41 _ _ (@Tropic.spot_intro q4 _ 7 _ 33 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                                                     have q44 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ q41 _ _ q42 _ _ q40) _ q43
                                                     have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 _ q13 _ (@Tropic.spot_intro q4 _ 5 q13 33 rfl rfl) q7 _ q14 _ _ (@Tropic.spot_intro q4 _ 7 _ 33 rfl rfl) rfl) _ q44
                                                     have q49 := Tropic.spot_intro q4 (({ base := 33, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hnatCast q5.T ^ 4) fun h => q11) (Tropic.fork q4 2 (fun h => q7)
                                                                                            (Tropic.fork q4 3 (fun h => q5.bar) fun h => q12))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q13) fun h => hnatCast q5.T) (Tropic.fork q4 7
                                                       (fun h => loud z + 1) (Tropic.fork q4 8 (fun h => 5 * loud z) fun h => Tropic.Op.sub q4 (loud z + 1) (5 * loud z)))) } : (Tropic.Basis q4)) :) 9 (Tropic.Op.sub q4 (loud z + 1)
                                                       (5 * loud z)) 33 rfl rfl
                                                     have q56 := fun (q54 : ¬Tropic.Good q4 true false q11) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast q5.n) 0) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q11)
                                                       (@And.left _ _ (@Settings.on_n q5)) (Tropic.Step.sign_cover _ _ q54)
                                                     have q57 := Tropic.Step.prod_sign q4 q12 q11 q13 rfl false false (@Tropic.Step.pow_even q4 _ q12 1 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q12)) (Classical.byContradiction q56)
                                                     have q59 := fun (q53 : Tropic.Good q4 true true q13) => Tropic.Step.prod_nz q4 q12 q11 q13 rfl q23 (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Step.sign_zero _ _ q57 q53)
                                                     have q65 := Tropic.spot_intro q4 (({ base := 33, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hnatCast q5.T ^ 4) fun h => q11) (Tropic.fork q4 2 (fun h => q7)
                                                                                            (Tropic.fork q4 3 (fun h => q5.bar) fun h => q12))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q13) fun h => hnatCast q5.T) (Tropic.fork q4 7
                                                       (fun h => loud z + 1) (Tropic.fork q4 8 (fun h => 5 * loud z) fun h => Tropic.Op.sub q4 (loud z + 1) (5 * loud z)))) } : (Tropic.Basis q4)) :) 1 q11 33 rfl rfl
                                                     have q66 := Tropic.checked q4 (({ base := 33, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hnatCast q5.T ^ 4) fun h => q11) (Tropic.fork q4 2 (fun h => q7)
                                                                                         (Tropic.fork q4 3 (fun h => q5.bar) fun h => q12))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q13) fun h => hnatCast q5.T) (Tropic.fork q4 7
                                                       (fun h => loud z + 1) (Tropic.fork q4 8 (fun h => 5 * loud z) fun h => Tropic.Op.sub q4 (loud z + 1) (5 * loud z)))) } : (Tropic.Basis q4)) :) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 2)) 5)
                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 3)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.swap
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 6)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 33 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 33 5)))))))) 33 rfl rfl
                                                     have q68 := fun (q1 : ¬loud z + 1 ≤ 5 * loud z) => have q48 := (fun (q46 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (loud z + 1) (5 * loud z))) => q1 (@Iff.mpr _ _
                                                       (@Tropic.Op.leSub q4 _ _) (@Tropic.Step.sign_cover q4 _ q46)) :); have q50 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q49 (Classical.byContradiction q48) :); have q61 := (fun
                                                       (q39 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q13 q7) => have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))
                                                       (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q39) (Tropic.Pack.spot (Nat.pow 33 9)) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q45) _ q51 :);
                                                       (Tropic.Lin.finish q4 (({ base := 33, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => hnatCast q5.T ^ 4) fun h => q11) (Tropic.fork q4 2 (fun h => q7)
                                                                                   (Tropic.fork q4 3 (fun h => q5.bar) fun h => q12))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q13) fun h => hnatCast q5.T) (Tropic.fork q4 7 (fun h =>
                                                       loud z + 1) (Tropic.fork q4 8 (fun h => 5 * loud z) fun h => Tropic.Op.sub q4 (loud z + 1) (5 * loud z)))) } : (Tropic.Basis q4)) :) true q13 true (Tropic.Pack.spot (Nat.pow 33 5))
                                                       (@Tropic.spot_intro q4 _ 5 q13 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 2)))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                       (Tropic.Pack.spot (Nat.pow 33 5)) 5))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 33 7))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.spot (Nat.pow 33 9)))) q52 3
                                                       (@Tropic.checked q4 _ _ 33 rfl rfl) q59 :) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 5 q13 33 rfl rfl) _ _ q14 (Classical.byContradiction q61) q25
                                                       (Tropic.Mag.twoMark q4 q6) :); have q63 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 _ q6 _ (@Tropic.Mag.strong q4 _ q6 q6 q7 _ q14 _ _ q33 q8 q31) 4) _ q62 :);
                                                       have q64 := (Tropic.Mag.plus _ _ _ _ q28 _ (Tropic.Mag.plus _ _ _ _ q38 _ q63) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q65 q24 q10 _ q64 q66 :);
                                                       (Tropic.Mag.finish _ _ q67 :)
                                                     exact Classical.byContradiction q68)) d),
    b.spec hp (b.bench.mild h), b.spec hp (b.bench.mild k)]
    with D l s t
  rw [b.bench.wave_diff D e,pointsTo,HX.act_sub_map] at l
  exact l.trans (s.sub t).symm

lemma spec_track {u v A} (ok : z.cfg.Pass u v A)
    {f} (h : b.bench.Short f) :
    ∀ᶠ D in b.filter, Same z.cfg.sea
      ((z.cfg.nib A).hit (b.color D (b.pointsTo f)))
      (b.color D (z.H.act (z.base.track A) (b.pointsTo f))) := by
  obtain ⟨d,e⟩ := b.bench.dye_track ok h
  filter_upwards [b.spec hp d,b.spec hp (b.bench.mild h)] with D l s
  rw [b.bench.wave_nib D e,pointsTo,HX.act_comp] at l
  exact (s.hit (z.cfg.nib_sea ok.ok)).trans l.symm

end Run.Session

end OAI.NumberTheory.EllipticRank.Casting
