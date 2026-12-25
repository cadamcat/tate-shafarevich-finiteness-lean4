-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.Beam
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.NightSky
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.MapLight
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Moored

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

namespace Run
open scoped OAI.NumberTheory.EllipticRank.Casting.Run
open Filter Params
variable [PrismAPI] (z : Run) [z.toPlayhouse.OffBook] [z.Starry]
    {t : Printing z.sheets} (col : z.Colored t)
    {p : HPrime} (hp : z.cfg.Has p) {s : Slot} {x : ℝˢ}
include col hp

lemma duplex {y a} {o} {i j : z.Bit o}
    (hs : z.cfg.Live s) (hx : z.cfg.Width x) (hy : z.cfg.Width y) (ha : z.cfg.CheapB a)
    (m : i.pair j ∈ₕ z.base.red₂ p ((z.plates t).MM s x y a))
    {r : z.cfg.Pen p} {e}
    (n : z.cfg.Note s r (z.cfg.atPrime p a))
    (pay : ((z.cfg.stroke (p := p) e).pen * r).Sends (z.cfg.plain s) (z.cfg.plain s)) :
    ∀ᶠ ω in z.deep p o, Same ((z.cfg.stroke e).pen.pull (z.cfg.stroke 8 ◃ z.cfg.plain s))
      (r.hit (ω.color i)) (ω.color j) := by
  have low := z.cfg.sea_plain hp hs
  have b := z.lamp_live hs
  have hw : z.cfg.Strip (max y s.mu) :=
    ⟨hy.strip.1.trans (le_max_left ..), max_le hy.strip.2 b.mu.2⟩
  have k : z.CardSound s x (max y s.mu) a :=
    ⟨b.1,z.strip_fits hx.strip,z.strip_fits hw,z.cheap_handy z.v ha⟩
  have l : s.b ≤ z.cfg.bar := by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := (cfg z).toSettings
                                  let q3 := q2.bar
                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                  let q6 := Tropic.Step.two q5
                                  let q7 := Tropic.Step.one q5
                                  have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Scale.v q2.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_sharp q2))
                                  have q9 := Tropic.Step.cmp_link q5 (Scale.v q2.G) (Scale.v q2.G) q7 (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                  let q10 := floorWide (cfg z)
                                  have q11 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q3) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z)))
                                                                        (Tropic.fork q5 3 (fun h => slotCap (cfg z)) fun h => q10))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q10) (Tropic.fork q5 6 (fun h => Scale.v
                                    (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q3) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5
                                    (HB.b (Slot.I s)) (slotCap (cfg z))))) }) 2 (Tropic.Step.cost q5 (slotCap (cfg z))) 11 rfl rfl
                                  have q12 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v (d (cfg z))) (slotCap (cfg z))) q10)
                                  have q13 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12)
                                  have q14 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q7 11 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q11 q13)
                                  have q15 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) (slotCap (cfg z)) q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap _)))
                                  have q16 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q3) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z)))
                                                                        (Tropic.fork q5 3 (fun h => slotCap (cfg z)) fun h => q10))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q10) (Tropic.fork q5 6 (fun h => Scale.v
                                    (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q3) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5
                                    (HB.b (Slot.I s)) (slotCap (cfg z))))) }) 3 (slotCap (cfg z)) 11 rfl rfl
                                  have q17 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v (d (cfg z))) (slotCap (cfg z))) q10)
                                  have q18 := Tropic.Mag.weak _ _ _ q6 _ _ q16 _ _ q11 (Tropic.Step.cost_lb q5 (slotCap (cfg z))) (Tropic.Step.cmp_z _ _ _ _ q15) q17
                                  have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 8 _ 11 rfl rfl) q3 _ (@Tropic.spot_intro q5 _ 1 q3 11 rfl rfl) _ _
                                    (@Tropic.spot_intro q5 _ 9 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q3))) _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 10 _ 11 rfl rfl) _ _ q16 _ _ (@Tropic.spot_intro q5 _ 9 _ 11 rfl rfl)
                                    (@Tropic.Op.subRow q5 _ _))
                                  have q24 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q3) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z)))
                                                                        (Tropic.fork q5 3 (fun h => slotCap (cfg z)) fun h => q10))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q10) (Tropic.fork q5 6 (fun h => Scale.v
                                    (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q3) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5
                                    (HB.b (Slot.I s)) (slotCap (cfg z))))) }) 8 (Tropic.Op.sub q5 (HB.b (Slot.I s)) q3) 11 rfl rfl
                                  have q27 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q3) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z)))
                                                                        (Tropic.fork q5 3 (fun h => slotCap (cfg z)) fun h => q10))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q10) (Tropic.fork q5 6 (fun h => Scale.v
                                    (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q3) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5
                                    (HB.b (Slot.I s)) (slotCap (cfg z))))) }) 10 (Tropic.Op.sub q5 (HB.b (Slot.I s)) (slotCap (cfg z))) 11 rfl rfl
                                  have q28 := Tropic.Op.leSub q5 (HB.b (Slot.I s)) (slotCap (cfg z))
                                  have q29 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (HB.b (Slot.I s)) (slotCap (cfg z)))) q28 (@And.left _ _ hs)
                                  have q31 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                  have q32 := @Iff.mp (0 < q3) (¬Tropic.Good q5 true true q3) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q3) q31
                                  have q36 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q3 q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                  have q40 := @Iff.mp _ (¬Tropic.Cmp q5 (slotCap (cfg z)) q10 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap _)))
                                  have q41 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q10 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide _)))
                                  have q42 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q3) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z)))
                                                                        (Tropic.fork q5 3 (fun h => slotCap (cfg z)) fun h => q10))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q10) (Tropic.fork q5 6 (fun h => Scale.v
                                    (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q3) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5
                                    (HB.b (Slot.I s)) (slotCap (cfg z))))) }) 4 q10 11 rfl rfl
                                  have q43 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q3) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z)))
                                                                        (Tropic.fork q5 3 (fun h => slotCap (cfg z)) fun h => q10))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q10) (Tropic.fork q5 6 (fun h => Scale.v
                                    (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q3) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5
                                    (HB.b (Slot.I s)) (slotCap (cfg z))))) }) 5 (Tropic.Step.cost q5 q10) 11 rfl rfl
                                  have q44 := Tropic.Mag.weak _ _ _ q6 _ _ q42 _ _ q43 (Tropic.Step.cost_lb q5 q10) (Tropic.Step.cmp_z _ _ _ _ q41) q17
                                  have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q10 _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q10 q12)) _ q44
                                  have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q7 11 rfl rfl))) _ q45
                                  have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q7 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 q10 11 rfl rfl) q40 q9 _ q46 (@Tropic.checked q5 _ _ 11 rfl rfl)
                                  have q48 := @Iff.mp _ (¬Tropic.Cmp q5 q10 (Scale.v (d (cfg z))) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide _)))
                                  have q49 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q3) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z)))
                                                                        (Tropic.fork q5 3 (fun h => slotCap (cfg z)) fun h => q10))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q10) (Tropic.fork q5 6 (fun h => Scale.v
                                    (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q3) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5
                                    (HB.b (Slot.I s)) (slotCap (cfg z))))) }) 0 q7 11 rfl rfl
                                  have q50 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v (d (cfg z))) (slotCap (cfg z))) q10) _ (Tropic.Mag.ofOne _ _ _ q49)
                                  have q51 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q3) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z)))
                                                                        (Tropic.fork q5 3 (fun h => slotCap (cfg z)) fun h => q10))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q10) (Tropic.fork q5 6 (fun h => Scale.v
                                    (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d (cfg z))))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q3) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5
                                    (HB.b (Slot.I s)) (slotCap (cfg z))))) }) 7 (Tropic.Step.cost q5 (Scale.v (d (cfg z)))) 11 rfl rfl
                                  have q52 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12)
                                  have q53 := Tropic.Mag.weak _ _ _ q6 _ _ (@Tropic.spot_intro q5 _ 6 _ 11 rfl rfl) _ _ q51 (Tropic.Step.cost_lb q5 (Scale.v (d (cfg z)))) (Tropic.Step.cmp_z _ _ _ _ q48) q17
                                  have q54 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q51 q52) _ q53
                                  have q55 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q7 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 6 _ 11 rfl rfl) q48 q9 _ (Tropic.Mag.plus _ _ _ _ q50 _ q54)
                                    (@Tropic.checked q5 _ _ 11 rfl rfl)
                                  have q57 := fun (q1 : ¬Slot.b s ≤ q3) => have q23 := (fun (q21 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 (HB.b (Slot.I s)) q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q3)
                                    (@Tropic.Step.sign_cover q5 _ q21)) :); have q25 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q24 (Classical.byContradiction q23) :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q20)
                                    (Tropic.Pack.spot (Nat.pow 11 8)) q25 :); have q34 := (fun (q19 : ¬Tropic.Promo q5 true q3 (slotCap (cfg z))) => have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                                    (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q16 q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q27 q29) :); (Tropic.Lin.finish q5
                                    ({ base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q3) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (slotCap (cfg z))) (Tropic.fork q5 3 (fun h => slotCap
                                         (cfg z)) fun h => q10))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q10) (Tropic.fork q5 6 (fun h => Scale.v (d (cfg z))) fun h => Tropic.Step.cost q5 (Scale.v (d (cfg z)))))
                                    (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) q3) (Tropic.fork q5 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q5 (HB.b (Slot.I s)) (slotCap (cfg z))))) }) true q3 true
                                    (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.spot
                                    (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 11 10))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q30) 0 (@Tropic.checked q5 _ _ 11 rfl rfl) q32 :) :); have q35 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q34) :);
                                    have q37 := (Tropic.Mag.weak _ _ _ q6 _ _ (@Tropic.spot_intro q5 _ 1 q3 11 rfl rfl) _ _ q16 q35 (Tropic.Step.cmp_z _ _ _ _ q36) q17 :); have q38 := (Tropic.Mag.plus _ _ _ _ q14 _
                                    (Tropic.Mag.plus _ _ _ _ q18 _ q37) :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                    (@And.right _ _ (@gaps_d _))) q9 _ q38 (@Tropic.checked q5 _ _ 11 rfl rfl) :); have q56 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q47) q55 :); (Tropic.Mag.finish _ _ q56 :)
                                  exact Classical.byContradiction q57)
  refine k.beam l n pay hp (z.base.Q.red_mono _ (col.guard_MM hs hx hy ha) m) ?_ ?_ ?_
  · exact Rod.pull_mono _ (sup_le (z.cfg.ghost_wind_berth ..) low)
  · rw [← Rod.pull_iff,← Rod.mul_pull,Rod.pull_iff]
    exact ((Wind.sends ..).mpr pay).on low
  · rw [Rod.pull_iff,←Rod.send_iff,Wind.send]
    exact (z.cfg.gust_le ..).trans low

end Run

end OAI.NumberTheory.EllipticRank.Casting
