-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.Beam
public import OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.DeepChart
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.NightSky
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.MapLight

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many Performance.padWire Performance.rawWire snapshot
  Program.script Scenery.theater

open HX.Obj in
private lemma pair_zero (z : Chassis) (p) {X Y : z.C.Obj}
    (f : X ⟶ₕ Y) {o} {i : z.H.Pin o X.wire} (m : i ∈ₕ z.red₂ p f.ker.zone) :
    i.pair 0 ∈ₕ z.red₂ p f.graph.zone := by
  have l : f.ker.prod ⊥ ≤ f.graph := by
    refine Sub.le_iff.mpr (fun x h => ?_)
    rw [Sub.mem_prod,Hom.mem_ker,Sub.mem_bot] at h
    exact Hom.mem_graph.mpr (h.1.trans h.2.symm)
  apply z.Q.red_mono p (show f.ker.zone.prod (⊥ : Y.Sub).zone ≤ _ from Sub.zone_le.mpr l)
  rw [QBar.red_prod]; simp [m]

open Params in
private lemma calm [PrismAPI] (z : Params) (p) :
    (z.stroke (p := p) 0).pen = 1 := by
  rw [← Wind.pen_one]
  congr 1
  have h := z.stroke_add (p := p) 0 0
  simpa using h.symm

namespace Run
open scoped OAI.NumberTheory.EllipticRank.Casting.Run
open Filter Params
variable [PrismAPI] (z : Run) [z.toPlayhouse.OffBook] [z.Starry]
    {t : Printing z.sheets} (col : z.Colored t)
    {p : HPrime} (hp : z.cfg.Has p) {s : Slot} {x : ℝˢ}
include col hp

lemma monochrome [Spectrum.WAPI] (g : Provisions z.p)
    (hs : z.cfg.Live s ∨ z.cfg.Extra s) (hx : z.cfg.Width x) :
    z.base.red₂ p ((z.plates t).ev s x).ker.zone ≤
      z.raft (p := p) (z.cfg.ghost s ⊔ z.cfg.sea) := by
  intro o i m
  have mem := pair_zero z.base p _ m
  rw [col.ev_card hs hx] at mem
  have mx : i ∈ₕ z.base.red₂ p (z.sheets.v x) :=
    z.base.Q.red_mono p ((z.plates t).ev s x).ker.hi m
  rw [z.axis_strip hx.strip] at mx

  let Y := z.cfg.ghost (p := p) s ⊔ z.cfg.sea
  have low : z.cfg.sea ≤ Y := le_sup_right
  have h := z.strip_fits hx.strip
  apply (z.deep_raft g hp (z.aboard_fleet p h mx) low).mpr

  have b := z.lamp hs
  have k : z.CardSound s x s.mu 1 :=
    ⟨b.1,h,z.strip_fits b.mu,z.handy_one⟩
  have l : s.b ≤ z.cfg.bar := by
    rcases hs with t|t
    · (set_option backward.isDefEq.respectTransparency false in
       let q2 := (cfg z).bar
       have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
       let q6 := Tropic.Step.one q5
       have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 50) q6) (@Iff.refl _) q3
       have q8 := Tropic.Step.cmp_link q5 (Scale.v (EjS 50)) (Ej 50) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
       let q9 := floorWide (cfg z)
       have q10 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z))) (Tropic.fork q5 3 (fun h =>
                                             slotCap (cfg z)) fun h => q9))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 6 (fun h => Scale.v (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d
         (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q2) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) (slotCap (cfg z))))) }) 2 (Tropic.Step.cost q5 (slotCap
         (cfg z))) 11 rfl rfl
       have q11 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v (d (cfg z))) (slotCap (cfg z))) q9)
       have q12 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
       have q13 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 11 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q10 q12)
       have q14 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (cfg z).u) (slotCap (cfg z)) q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap _)))
       let q15 := Tropic.Step.two q5
       have q16 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z))) (Tropic.fork q5 3 (fun h =>
                                             slotCap (cfg z)) fun h => q9))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 6 (fun h => Scale.v (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d
         (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q2) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) (slotCap (cfg z))))) }) 3 (slotCap (cfg z)) 11 rfl rfl
       have q17 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v (d (cfg z))) (slotCap (cfg z))) q9)
       have q18 := Tropic.Mag.weak _ _ _ q15 _ _ q16 _ _ q10 (Tropic.Step.cost_lb q5 (slotCap (cfg z))) (Tropic.Step.cmp_z _ _ _ _ q14) q17
       have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 8 _ 11 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 9 _ 11 rfl rfl)
         (@Tropic.Op.subRow q5 _ q2))) _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 10 _ 11 rfl rfl) _ _ q16 _ _ (@Tropic.spot_intro q5 _ 9 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _))
       have q24 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z))) (Tropic.fork q5 3 (fun h =>
                                             slotCap (cfg z)) fun h => q9))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 6 (fun h => Scale.v (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d
         (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q2) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) (slotCap (cfg z))))) }) 8 (Tropic.Op.sub q5 (HB.b
         (Slot.I s)) q2) 11 rfl rfl
       have q27 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z))) (Tropic.fork q5 3 (fun h =>
                                             slotCap (cfg z)) fun h => q9))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 6 (fun h => Scale.v (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d
         (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q2) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) (slotCap (cfg z))))) }) 10 (Tropic.Op.sub q5 (HB.b (Slot.I s))
         (slotCap (cfg z))) 11 rfl rfl
       have q28 := Tropic.Op.leSub q5 (HB.b (Slot.I s)) (slotCap (cfg z))
       have q29 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (HB.b (Slot.I s)) (slotCap (cfg z)))) q28 (@And.left _ _ t)
       have q31 := Settings.gaps ((Playhouse.high z.toPlayhouse).toSettings)
       have q32 := @Iff.mp (0 < (Playhouse.high z.toPlayhouse).bar) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (And.left (And.right (And.right q31)))
       have q36 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (cfg z).u) q2 q6) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
       have q40 := @Iff.mp _ (¬Tropic.Cmp q5 (slotCap (cfg z)) q9 q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap _)))
       have q41 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (cfg z).u) q9 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide _)))
       have q42 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z))) (Tropic.fork q5 3 (fun h =>
                                             slotCap (cfg z)) fun h => q9))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 6 (fun h => Scale.v (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d
         (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q2) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) (slotCap (cfg z))))) }) 4 q9 11 rfl rfl
       have q43 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z))) (Tropic.fork q5 3 (fun h =>
                                             slotCap (cfg z)) fun h => q9))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 6 (fun h => Scale.v (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d
         (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q2) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) (slotCap (cfg z))))) }) 5 (Tropic.Step.cost q5 q9) 11 rfl rfl
       have q44 := Tropic.Mag.weak _ _ _ q15 _ _ q42 _ _ q43 (Tropic.Step.cost_lb q5 q9) (Tropic.Step.cmp_z _ _ _ _ q41) q17
       have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q9 _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q9 q11)) _ q44
       have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 11 rfl rfl))) _ q45
       have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 q9 11 rfl rfl) q40 q8 _ q46 (@Tropic.checked q5 _ _ 11 rfl rfl)
       have q48 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (Scale.v (d (cfg z))) q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide _)))
       have q49 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z))) (Tropic.fork q5 3 (fun h =>
                                             slotCap (cfg z)) fun h => q9))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 6 (fun h => Scale.v (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d
         (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q2) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) (slotCap (cfg z))))) }) 0 q6 11 rfl rfl
       have q50 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v (d (cfg z))) (slotCap (cfg z))) q9) _ (Tropic.Mag.ofOne _ _ _ q49)
       have q51 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z))) (Tropic.fork q5 3 (fun h =>
                                             slotCap (cfg z)) fun h => q9))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 6 (fun h => Scale.v (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d
         (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q2) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) (slotCap (cfg z))))) }) 7 (Tropic.Step.cost q5 (Scale.v (d
         (cfg z)))) 11 rfl rfl
       have q52 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
       have q53 := Tropic.Mag.weak _ _ _ q15 _ _ (@Tropic.spot_intro q5 _ 6 _ 11 rfl rfl) _ _ q51 (Tropic.Step.cost_lb q5 (Scale.v (d (cfg z)))) (Tropic.Step.cmp_z _ _ _ _ q48) q17
       have q54 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q51 q52) _ q53
       have q55 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 6 _ 11 rfl rfl) q48 q8 _ (Tropic.Mag.plus _ _ _ _ q50 _ q54) (@Tropic.checked q5 _ _ 11 rfl rfl)
       have q57 := fun (q1 : ¬Slot.b s ≤ q2) => have q23 := (fun (q21 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 (HB.b (Slot.I s)) q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q2) (@Tropic.Step.sign_cover q5 _ q21)) :);
         have q25 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q24 (Classical.byContradiction q23) :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q20) (Tropic.Pack.spot (Nat.pow 11 8)) q25 :); have q34 := (fun
         (q19 : ¬Tropic.Promo q5 true q2 (slotCap (cfg z))) => have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q16 q19) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 11 10))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q27 q29) :); (Tropic.Lin.finish q5
         ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z))) (Tropic.fork q5 3 (fun h => slotCap (cfg z)) fun h => q9)))
              (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 6 (fun h => Scale.v (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b
         (Slot.I s)) q2) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) (slotCap (cfg z))))) }) true q2 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl)
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))))
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.plus (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q30) 0 (@Tropic.checked q5 _ _ 11 rfl rfl) q32 :) :); have q35 := (Tropic.Step.promo_cmp _ _ _ _
         (Classical.byContradiction q34) :); have q37 := (Tropic.Mag.weak _ _ _ q15 _ _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) _ _ q16 q35 (Tropic.Step.cmp_z _ _ _ _ q36) q17 :); have q38 := (Tropic.Mag.plus _ _ _ _ q13 _
         (Tropic.Mag.plus _ _ _ _ q18 _ q37) :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q2 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
         (@gaps_d _))) q8 _ q38 (@Tropic.checked q5 _ _ 11 rfl rfl) :); have q56 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q47) q55 :); (Tropic.Mag.finish _ _ q56 :)
       exact Classical.byContradiction q57)
    · (set_option backward.isDefEq.respectTransparency false in
       let q2 := (cfg z).bar
       have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
       let q6 := Tropic.Step.one q5
       have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 50) q6) (@Iff.refl _) q3
       have q8 := Tropic.Step.cmp_link q5 (Scale.v (EjS 50)) (Ej 50) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
       let q9 := floorWide (cfg z)
       have q10 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z))) (Tropic.fork q5 3 (fun h =>
                                             slotCap (cfg z)) fun h => q9))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 6 (fun h => Scale.v (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d
         (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q2) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) (slotCap (cfg z))))) }) 2 (Tropic.Step.cost q5 (slotCap
         (cfg z))) 11 rfl rfl
       have q11 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v (d (cfg z))) (slotCap (cfg z))) q9)
       have q12 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
       have q13 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 11 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q10 q12)
       have q14 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (cfg z).u) (slotCap (cfg z)) q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap _)))
       let q15 := Tropic.Step.two q5
       have q16 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z))) (Tropic.fork q5 3 (fun h =>
                                             slotCap (cfg z)) fun h => q9))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 6 (fun h => Scale.v (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d
         (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q2) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) (slotCap (cfg z))))) }) 3 (slotCap (cfg z)) 11 rfl rfl
       have q17 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v (d (cfg z))) (slotCap (cfg z))) q9)
       have q18 := Tropic.Mag.weak _ _ _ q15 _ _ q16 _ _ q10 (Tropic.Step.cost_lb q5 (slotCap (cfg z))) (Tropic.Step.cmp_z _ _ _ _ q14) q17
       have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 8 _ 11 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 9 _ 11 rfl rfl)
         (@Tropic.Op.subRow q5 _ q2))) _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 10 _ 11 rfl rfl) _ _ q16 _ _ (@Tropic.spot_intro q5 _ 9 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _))
       have q24 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z))) (Tropic.fork q5 3 (fun h =>
                                             slotCap (cfg z)) fun h => q9))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 6 (fun h => Scale.v (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d
         (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q2) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) (slotCap (cfg z))))) }) 8 (Tropic.Op.sub q5 (HB.b
         (Slot.I s)) q2) 11 rfl rfl
       have q27 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z))) (Tropic.fork q5 3 (fun h =>
                                             slotCap (cfg z)) fun h => q9))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 6 (fun h => Scale.v (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d
         (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q2) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) (slotCap (cfg z))))) }) 10 (Tropic.Op.sub q5 (HB.b (Slot.I s))
         (slotCap (cfg z))) 11 rfl rfl
       have q28 := Tropic.Op.leSub q5 (HB.b (Slot.I s)) (slotCap (cfg z))
       have q29 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (HB.b (Slot.I s)) (slotCap (cfg z)))) q28 (@And.right _ _ (@And.right _ _ t))
       have q31 := Settings.gaps ((Playhouse.high z.toPlayhouse).toSettings)
       have q32 := @Iff.mp (0 < (Playhouse.high z.toPlayhouse).bar) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (And.left (And.right (And.right q31)))
       have q36 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (cfg z).u) q2 q6) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
       have q40 := @Iff.mp _ (¬Tropic.Cmp q5 (slotCap (cfg z)) q9 q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap _)))
       have q41 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (cfg z).u) q9 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide _)))
       have q42 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z))) (Tropic.fork q5 3 (fun h =>
                                             slotCap (cfg z)) fun h => q9))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 6 (fun h => Scale.v (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d
         (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q2) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) (slotCap (cfg z))))) }) 4 q9 11 rfl rfl
       have q43 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z))) (Tropic.fork q5 3 (fun h =>
                                             slotCap (cfg z)) fun h => q9))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 6 (fun h => Scale.v (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d
         (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q2) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) (slotCap (cfg z))))) }) 5 (Tropic.Step.cost q5 q9) 11 rfl rfl
       have q44 := Tropic.Mag.weak _ _ _ q15 _ _ q42 _ _ q43 (Tropic.Step.cost_lb q5 q9) (Tropic.Step.cmp_z _ _ _ _ q41) q17
       have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q9 _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q9 q11)) _ q44
       have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 11 rfl rfl))) _ q45
       have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 q9 11 rfl rfl) q40 q8 _ q46 (@Tropic.checked q5 _ _ 11 rfl rfl)
       have q48 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (Scale.v (d (cfg z))) q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide _)))
       have q49 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z))) (Tropic.fork q5 3 (fun h =>
                                             slotCap (cfg z)) fun h => q9))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 6 (fun h => Scale.v (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d
         (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q2) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) (slotCap (cfg z))))) }) 0 q6 11 rfl rfl
       have q50 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v (d (cfg z))) (slotCap (cfg z))) q9) _ (Tropic.Mag.ofOne _ _ _ q49)
       have q51 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z))) (Tropic.fork q5 3 (fun h =>
                                             slotCap (cfg z)) fun h => q9))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 6 (fun h => Scale.v (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d
         (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q2) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) (slotCap (cfg z))))) }) 7 (Tropic.Step.cost q5 (Scale.v (d
         (cfg z)))) 11 rfl rfl
       have q52 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
       have q53 := Tropic.Mag.weak _ _ _ q15 _ _ (@Tropic.spot_intro q5 _ 6 _ 11 rfl rfl) _ _ q51 (Tropic.Step.cost_lb q5 (Scale.v (d (cfg z)))) (Tropic.Step.cmp_z _ _ _ _ q48) q17
       have q54 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q51 q52) _ q53
       have q55 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 6 _ 11 rfl rfl) q48 q8 _ (Tropic.Mag.plus _ _ _ _ q50 _ q54) (@Tropic.checked q5 _ _ 11 rfl rfl)
       have q57 := fun (q1 : ¬Slot.b s ≤ q2) => have q23 := (fun (q21 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 (HB.b (Slot.I s)) q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q2) (@Tropic.Step.sign_cover q5 _ q21)) :);
         have q25 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q24 (Classical.byContradiction q23) :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q20) (Tropic.Pack.spot (Nat.pow 11 8)) q25 :); have q34 := (fun
         (q19 : ¬Tropic.Promo q5 true q2 (slotCap (cfg z))) => have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (@Tropic.Lin.ofNotPromo q5 _ q2 _ _ _ q16 q19) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 11 10))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q27 q29) :); (Tropic.Lin.finish q5
         ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z))) (Tropic.fork q5 3 (fun h => slotCap (cfg z)) fun h => q9)))
              (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q9) (Tropic.fork q5 6 (fun h => Scale.v (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b
         (Slot.I s)) q2) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) (slotCap (cfg z))))) }) true q2 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl)
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))))
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.plus (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q30) 0 (@Tropic.checked q5 _ _ 11 rfl rfl) q32 :) :); have q35 := (Tropic.Step.promo_cmp _ _ _ _
         (Classical.byContradiction q34) :); have q37 := (Tropic.Mag.weak _ _ _ q15 _ _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) _ _ q16 q35 (Tropic.Step.cmp_z _ _ _ _ q36) q17 :); have q38 := (Tropic.Mag.plus _ _ _ _ q13 _
         (Tropic.Mag.plus _ _ _ _ q18 _ q37) :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q2 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
         (@gaps_d _))) q8 _ q38 (@Tropic.checked q5 _ _ 11 rfl rfl) :); have q56 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q47) q55 :); (Tropic.Mag.finish _ _ q56 :)
       exact Classical.byContradiction q57)

  have n : z.cfg.Note s 1 (z.cfg.atPrime p 1) := by
    rw [show z.cfg.atPrime p 1 = 1 by (suffices q0 : ∀ (capture : Production), ∀ {x27 : Nat.Primes}, @Eq ((FinEmb capture.K x27) → (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                         ⟨PUnit.unit, capture.toStationField⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture.toStationField⟩))) → Matrix capture.L capture.L capture.K) (fun
                                         (x28 : FinEmb capture.K x27) => @OfNat.ofNat ((@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture.toStationField⟩))
                                         (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture.toStationField⟩))) → Matrix capture.L capture.L capture.K) (nat_lit 1) (@One.toOfNat1
                                         ((@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture.toStationField⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                         ⟨PUnit.unit, capture.toStationField⟩))) → Matrix capture.L capture.L capture.K) (@Pi.instOne (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                         ⟨PUnit.unit, capture.toStationField⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture.toStationField⟩))) (fun a => Matrix capture.L capture.L capture.K) (fun
                                         (x29 : @AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture.toStationField⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                         ⟨PUnit.unit, capture.toStationField⟩))) => @Matrix.one capture.L capture.K (fun a b => Classical.propDecidable (a = b)) _ _)))) (@OfNat.ofNat
                                         ((FinEmb capture.K x27) → (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture.toStationField⟩))
                                         (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture.toStationField⟩))) → Matrix capture.L capture.L capture.K) (nat_lit 1) (@One.toOfNat1
                                         ((FinEmb capture.K x27) → (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture.toStationField⟩))
                                         (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture.toStationField⟩))) → Matrix capture.L capture.L capture.K) (@Pi.instOne (FinEmb capture.K x27) (fun
                                         (x28 : FinEmb capture.K x27) => (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture.toStationField⟩))
                                         (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture.toStationField⟩))) → Matrix capture.L capture.L capture.K) (fun (x28 : FinEmb capture.K x27) => @Pi.instOne
                                         (@AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture.toStationField⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                         ⟨PUnit.unit, capture.toStationField⟩))) (fun a => Matrix capture.L capture.L capture.K) (fun (x29 : @AlgEquiv ℚ capture.K capture.K _ _ _ (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1
                                         ⟨PUnit.unit, capture.toStationField⟩)) (@DivisionRing.toRatAlgebra capture.K _ (NF.Gal._proof_1 ⟨PUnit.unit, capture.toStationField⟩))) => @Matrix.one capture.L capture.K (fun a b =>
                                         Classical.propDecidable (a = b)) _ _))))) from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          let q4 := z.p
                                          let q7 := (cfg z).k
                                          let q8 := NF.Gal q7
                                          let q9 := (cfg z).L
                                          have q24 := NF.instOneElArrMat_1._proof_1 q7 (NF.fin q7 p) q8 q9
                                          have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q4 q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                            (fixed Production) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q4) _ q10 :); have q12 := (Transfer.Prog.models_push _
                                            (fun ρ => Scenery) (fixed Scenery) _ (sceneOf q4) _ (fun i => (q2 i).toScenery) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1
                                            (sceneOf q4)) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((cfg z).k) _ (fun i => (q2 i).toStationField)
                                            (@Transfer.Prog.models_empty q1) q13 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => Gal((q2 i).K/ℚ)) (@Transfer.Prog.models_empty q1)
                                            (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q7 _ _ (@Transfer.Prog.models_empty q1) q13)) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                            ρ.2.L) _ _ q12 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q9 _ (fun i => (q2 i).L) q17 q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                            StationField) (fixed StationField) _ q7 _ (fun i => (q2 i).toStationField) q19 q13 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElArrMat._proof_1 q7 q8 q9) _ q20 :);
                                            have q25 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q7 _ (fun i => (q2 i).toStationField) (@Transfer.Prog.models_empty q1) q13 :); have q36 := (fun
                                            (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q5 q14 q6 :); have q16 := (Transfer.Prog.models_push _
                                            (fun ρ => Type) (GermKit.U.standard Type) _ ((cfg z).L) _ (fun i => (q2 i).L) q15 (@Transfer.Prog.rep_readType q1 _ _ _ _ q12) :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
                                            Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) (branch (cfg z)) _ 1 _ (fun (x44 : ShelfModel.Sample) => @OfNat.ofNat (Gal((q2 x44).K/ℚ) → Matrix (q2 x44).L (q2 x44).L (q2 x44).K) (nat_lit 1)
                                            (@One.toOfNat1 (Gal((q2 x44).K/ℚ) → Matrix (q2 x44).L (q2 x44).L (q2 x44).K) (@Pi.instOne (Gal((q2 x44).K/ℚ)) (fun a => Matrix (q2 x44).L (q2 x44).L (q2 x44).K) (fun (x45 : Gal((q2 x44).K/ℚ)) =>
                                            @Matrix.one ((q2 x44).L) ((q2 x44).K) (fun a b => Classical.propDecidable (a = b)) _ _)))) q16 q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (atPrime._proof_1 (cfg z) p 1) _ q22 :);
                                            have q26 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ q5 q25 q6 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q26 :);
                                            have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.fin q7 p) _ (fun i => FinEmb (q2 i).K (q5 i)) (@Transfer.Prog.models_empty q1) q27 :);
                                            have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => Gal((q2 i).K/ℚ)) q28 (@Transfer.Prog.rep_readType q1 _ _ _ _ q25) :);
                                            have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q9 _ (fun i => (q2 i).L) q29 q18 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                            (fixed StationField) _ q7 _ (fun i => (q2 i).toStationField) q30 q13 :); have q32 := (Transfer.tr_eq _ _ (atPrime (cfg z) p 1) _ _ _ q23 (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q31) :);
                                            have q34 := (fun (q33 : ShelfModel.Sample) => @q0 (q2 q33) (q5 q33) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q32 q34) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                            (@Transfer.tr_std q1 Type Nat.Primes) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q38 :)
                                          exact Transfer.doneClose _ _ q40); clear p hp monochrome m mem mx Y low; intro capture p); rfl]
    exact z.cfg.note_one _
  have h₀ : ∀ᶠ ω in z.deep p o, ω.color 0 ∈ₗ Y :=
    (z.deep_raft g hp (Zone.zero_mem _) low).mp (Zone.zero_mem _)
  have u := k.beam (e := 0) l n (by
    rw [calm]
    exact Rod.Sends.mul (Rod.sends_one.mpr le_rfl) (Rod.sends_one.mpr le_rfl))
    hp mem (by rw [calm,Rod.one_pull]) (Rod.sends_one.mpr low) low
  filter_upwards [u,h₀] with ω v a
  rw [Rod.one_hit] at v
  exact v.holds.mpr a

end Run

end OAI.NumberTheory.EllipticRank.Casting
