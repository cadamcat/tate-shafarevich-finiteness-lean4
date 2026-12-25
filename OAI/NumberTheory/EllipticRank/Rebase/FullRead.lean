-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Rebase.ThroughPre
public import OAI.NumberTheory.EllipticRank.Rebase.PrefixSplit
public import OAI.NumberTheory.EllipticRank.Rebase.Ember

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

variable {p x a} (hp : b.paper.Has p) (hx : b.paper.Width x)
    (ha : b.paper.Width a) (ax : a ≤ₐ[b.paper.sharp.v] x)
include hp hx ha ax

theorem cut_vy : (b.paper.cut p x a).comp (b.paper.vy p a x 1) = Hom.id _ :=
  ((b.sends_cut hp hx ha ax).comp (b.sends_vy hp (ha.pass hx ax))).self
    (z.cut_vy hp (b.width ha) (b.width hx) (b.near_le ax))

theorem cut_comp {w} (hw : b.paper.Width w) (xw : x ≤ₐ[b.paper.sharp.v] w) :
    (b.paper.cut p x a).comp (b.paper.cut p w x) = b.paper.cut p w a :=
  ((b.sends_cut hp hx ha ax).comp (b.sends_cut hp hw hx xw)).eq
    (b.sends_cut hp hw ha (by (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1
                               let q2 := (paper b).toSettings
                               let q3 := Scale.v q2.sharp
                               let q4 := max (a - w) 0
                               have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                               let q7 := Tropic.Step.zero q6
                               let q8 := Tropic.Op.sub q6 q4 q7
                               let q9 := Tropic.Step.one q6
                               let q10 : (Tropic.Basis q6) := { base := 29, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q7) fun h => q4)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                                                  (fun h => max (a - x) 0) fun h => q9) (Tropic.fork q6 5 (fun h => a - w) fun h => w))) (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7 (fun h => a) fun h =>
                                 Tropic.Op.sub q6 q4 (a - w)) (Tropic.fork q6 9 (fun h => a - x) fun h => x)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Tropic.Op.sub q6 (max (a - x) 0) (a - x)) fun h => x - w) (Tropic.fork q6 13
                                 (fun h => Tropic.Op.sub q6 (max (x - w) 0) (x - w)) fun h => max (x - w) 0))) }
                               have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 0 q8 29 rfl rfl) _ _ (Tropic.spot_intro q6 q10 1 q7 29 rfl rfl) _ _ (Tropic.spot_intro q6 q10 2 q4 29 rfl rfl) (Tropic.Op.subRow q6 q4 q7)
                               have q12 := Tropic.Lin.ofZero _ _ false q4 _ (Tropic.Lin.rzNeg _ _ _ q11)
                               have q13 := Tropic.Lin.ofGood _ _ false q4 false _ _ (Tropic.spot_intro q6 q10 1 q7 29 rfl rfl) rfl
                               let q15 := Tropic.Step.two q6
                               have q16 := Tropic.spot_intro q6 q10 14 (max (x - w) 0) 29 rfl rfl
                               have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 5 _ 29 rfl rfl) w _ (@Tropic.spot_intro q6 q10 6 w 29 rfl rfl) a _
                                 (@Tropic.spot_intro q6 q10 7 a 29 rfl rfl) (@Tropic.Op.subRow q6 a w))) _ (@Tropic.Lin.rzPlus q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 8 _ 29 rfl rfl) _ _
                                 (@Tropic.spot_intro q6 q10 5 _ 29 rfl rfl) q4 _ (Tropic.spot_intro q6 q10 2 q4 29 rfl rfl) (@Tropic.Op.subRow q6 q4 _)) _ (Tropic.Lin.rzNeg _ _ _ q11))
                               have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 9 (a - x) 29 rfl rfl) _ _ (Tropic.spot_intro q6 q10 10 x 29 rfl rfl) _ _ (Tropic.spot_intro q6 q10 7 a 29 rfl rfl) (Tropic.Op.subRow q6 a x)
                               have q20 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 11 _ 29 rfl rfl) _ _ (Tropic.spot_intro q6 q10 9 (a - x) 29 rfl rfl) _ _
                                 (@Tropic.spot_intro q6 q10 3 _ 29 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                               have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 12 (x - w) 29 rfl rfl) _ _ (Tropic.spot_intro q6 q10 6 w 29 rfl rfl) _ _ (Tropic.spot_intro q6 q10 10 x 29 rfl rfl) (Tropic.Op.subRow q6 x w)
                               have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 13 _ 29 rfl rfl) _ _ (Tropic.spot_intro q6 q10 12 (x - w) 29 rfl rfl) _ _ q16
                                 (@Tropic.Op.subRow q6 _ _)))
                               have q23 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q22)
                               have q24 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q7)
                               have q25 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q6 q10 1 q7 29 rfl rfl) q24
                               let q29 := q2.bar
                               have q30 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q29 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                               have q31 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q29 q9 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q30)
                               have q39 := Tropic.spot_intro q6 q10 3 (max (a - x) 0) 29 rfl rfl
                               have q46 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q6 q10 11 _ 29 rfl rfl) (Tropic.Op.maxX q6 (a - x) q7)
                               have q48 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q6 q10 13 _ 29 rfl rfl) (Tropic.Op.maxX q6 (x - w) q7)
                               have q64 := fun (q1 : ¬AlmostLE q3 a w) => have q28 := (fun (q27 : ¬Tropic.Cmp q6 q3 q9 q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q32 := (Tropic.Step.cmp_link _ _ _ _
                                 (Classical.byContradiction q28) q31 :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q10 4 q9 29 rfl rfl) _ _ (Tropic.spot_intro q6 q10 2 q4 29 rfl rfl) (Classical.byContradiction q28) q31
                                 (Tropic.Mag.rootMark q6 q3) :); have q60 := (fun (q14 : Tropic.Cmp q6 q15 q4 q8) => have q34 := (fun (q26 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q4 (a - w))) => Tropic.Step.cmp_link _ _ _ _ q14 q32
                                 (Tropic.Op.maxComp q6 (a - w) q7 q26) :); have q35 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q34) :); have q36 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _
                                 (@Tropic.spot_intro q6 q10 8 _ 29 rfl rfl) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 1)) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) q36 :);
                                 have q38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q23) _ q37 :); have q45 := (fun (q40 : Tropic.Promo q6 true q8 (max (a - x) 0)) => have q41 := (Tropic.Step.cmp_link _ q15 _ _
                                 (Tropic.Step.promo_cmp _ _ _ _ q40) (Tropic.Step.cmp_link _ _ _ _ q14 q32) :); have q43 := (Tropic.Mag.plus _ _ _ _ q42 _ (@Tropic.Mag.plus q6 q10 q3 _ (@Tropic.Mag.weak q6 q10 q3 q15 q4 _
                                 (Tropic.spot_intro q6 q10 2 q4 29 rfl rfl) q8 _ (Tropic.spot_intro q6 q10 0 q8 29 rfl rfl) q14 q32 (@Tropic.Mag.twoMark q6 q3)) _ (@Tropic.Mag.weak q6 q10 q3 q15 q8 _
                                 (Tropic.spot_intro q6 q10 0 q8 29 rfl rfl) _ _ q39 (Tropic.Step.promo_cmp _ _ _ _ q40) (Tropic.Step.cmp_link _ _ _ _ q14 q32) (@Tropic.Mag.twoMark q6 q3))) :);
                                 have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q6 q10 4 q9 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) ax) q41 _ q43 (@Tropic.checked q6 q10 _ 29 rfl rfl) :);
                                 (Tropic.Mag.finish _ _ q44 :) :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q39 q45) (Tropic.Pack.spot
                                 (Nat.pow 29 11)) q46 :); have q53 := (fun (q51 : Tropic.Good q6 true true q8) => have q52 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q6 (a - w) q7) q51 :);
                                 (Tropic.Step.cmp_link _ _ _ _ q14 q32 q52 :) :); have q55 := (fun (q17 : ¬Tropic.Promo q6 true q8 (max (x - w) 0)) => have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 29 14))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q16 q17) (Tropic.Pack.spot (Nat.pow 29 13)) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ q38 _ (Tropic.Lin.plus _ _ _ _ _ q47 _ q49) :);
                                 (Tropic.Lin.finish q6 q10 true q8 true (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.spot_intro q6 q10 0 q8 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                 (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12))
                                 (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot
                                 (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))) (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))) (Tropic.Pack.spot
                                 (Nat.pow 29 13))))) q50 0 (@Tropic.checked q6 q10 _ 29 rfl rfl) q53 :) :); have q56 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q55) :); have q57 := (Tropic.Step.cmp_link _ q15 _ _ q56
                                 (Tropic.Step.cmp_link _ _ _ _ q14 q32) :); have q58 := (Tropic.Mag.plus _ _ _ _ q42 _ (@Tropic.Mag.plus q6 q10 q3 _ (@Tropic.Mag.weak q6 q10 q3 q15 q4 _ (Tropic.spot_intro q6 q10 2 q4 29 rfl rfl) q8 _
                                 (Tropic.spot_intro q6 q10 0 q8 29 rfl rfl) q14 q32 (@Tropic.Mag.twoMark q6 q3)) _ (@Tropic.Mag.weak q6 q10 q3 q15 q8 _ (Tropic.spot_intro q6 q10 0 q8 29 rfl rfl) _ _ q16 q56
                                 (Tropic.Step.cmp_link _ _ _ _ q14 q32) (@Tropic.Mag.twoMark q6 q3))) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q6 q10 4 q9 29 rfl rfl) (@Iff.mp _ _
                                 (@Iff.refl _) xw) q57 _ q58 (@Tropic.checked q6 q10 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :) :); have q61 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                 (Tropic.spot_intro q6 q10 0 q8 29 rfl rfl) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 1)) q13 (Tropic.Pack.spot (Nat.pow 29 0)) q61 :);
                                 (Tropic.Lin.finish q6 q10 false q4 false (Tropic.Pack.spot (Nat.pow 29 2)) (@Tropic.spot_intro _ _ 2 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.spot (Nat.pow 29 0))))
                                    (Tropic.Lin.plus _ _ _ _ _ q12 _ q62) 0 (@Tropic.checked q6 q10 _ 29 rfl rfl) q32 :)
                               exact Classical.byContradiction q64)))
    (z.cut_comp hp (b.width ha) (b.width hx) (b.width hw) (b.near_le ax) (b.near_le xw))

theorem down_read (s : Slot) (d) :
    ((b.paper.arc p a s.a s.b).comp (b.paper.cut p x a)).preimage
        ((b.paper.Vy a p).rollIm d) =
      (b.rf x p).down (((z.arc p a s.a s.b).comp (z.cut p x a)).preimage
        ((z.Vy a p).rollIm d)) := by
  have f := b.ff (b.slim ha) hp
  rw [Hom.preimage_comp,Hom.preimage_comp,
    ← f.roll_down ((b.syncU.free_bind hp (b.width ha)).inf_rollIm (z.free_Vy_dim hp _) _),
    (b.sends_arc hp ha s.a_pos s.b).pre_projector
      ((z.arc_on hp (b.width ha) s.a_pos).proj s.b),
    (b.sends_cut hp hx ha ax).preimage (b.ff (b.slim hx) hp) f
      (b.syncL.cut hp (b.width ha) (b.width hx) (b.near_le ax))]
  rw [Hom.image_rollIm]
  exact Sub.roll_le_rollIm ..

variable {s h} (hs : b.paper.Live s) (hh : b.paper.G.Mod h)
include hs hh

theorem suffix_rolls (g : s.t * p.log + h * s.b ≤ₐ[b.paper.sharp.v] a) :
    ((b.paper.arc p a s.a s.b).comp (b.paper.cut p x a)).preimage
        ((b.paper.Vy a p).rollIm (b.paper.G.res h)) ≤
      (b.paper.ey s p x).preimage ((b.paper.Y s p .canon).rollIm (b.paper.G.res h)) := by
  rw [b.down_read hp hx ha ax, ← b.rollY hs hp b.paper.valid_canon]
  exact (down_mono _ (z.prefix_le_ey hs hp (b.width hx) (b.width ha) (b.near_le ax) hh
    (b.near_le g))).trans ((b.sends_ey hs hp hx).down_pre _)

set_option maxHeartbeats 400000 in
/-- Prefix comparison after rebasing. -/
theorem full_read {e : ℕˢ} (he : a =ₐ[b.paper.sharp.v] b.paper.fare p e)
    (g : a + h * s.b ≤ₐ[b.paper.sharp.v] s.t * p.log) :
    (b.paper.ey s p x).preimage
      ((b.paper.powY s p .canon e).range ⊔
        (b.paper.Y s p .canon).rollIm (z.G.res h)) =
      ((b.paper.arc p a s.a s.b).comp (b.paper.cut p x a)).preimage
        ((b.paper.Vy a p).rollIm (z.G.res h)) := by
  -- First widen x to w ≥ s.t ℓ so that ey lifts on lower frame
  let w := max x (s.t * p.log)
  have hw : b.paper.Width w := by unfold w; (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1
                                             let q2 := (paper b).toParams
                                             let q3 := Slot.t s * HPrime.log p
                                             let q4 := max x q3
                                             have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                             let q8 := Params.d q2
                                             let q9 := Scale.v q8
                                             let q10 := Tropic.Step.one q7
                                             let q13 := Tropic.Op.sub q7 q4 q3
                                             have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             let q15 := Tropic.Op.inv q7 2
                                             let q16 := Params.slotCap q2
                                             let q17 := Params.floorWide q2
                                             let q18 : (Tropic.Basis q7) := { base := 15, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q4) (Tropic.fork q7 2 (fun h => x) fun h =>
                                                                                q13)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q3) fun h => 1 / 2) (Tropic.fork q7 6 (fun h => q15) (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 (1 / 2)
                                                                                (HPrime.log p)) fun h => HPrime.log p)))) (Tropic.fork q7 12 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => Tropic.Op.sub q7 q4 x) fun h => Tropic.Op.sub q7
                                               (Slot.t s) q16) (Tropic.fork q7 11 (fun h => q16) fun h => Slot.t s)) (Tropic.fork q7 14 (Tropic.fork q7 13 (fun h => Tropic.Step.cost q7 q16) fun h => q9) (Tropic.fork q7 15 (fun h =>
                                               Tropic.Step.cost q7 q9) (Tropic.fork q7 16 (fun h => q17) fun h => Tropic.Step.cost q7 q17)))) }
                                             have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q18 3 q13 15 rfl rfl) _ _ (Tropic.spot_intro q7 q18 4 q3 15 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q4 15 rfl rfl)
                                               (Tropic.Op.subRow q7 q4 q3)
                                             have q20 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q19)
                                             have q22 := Tropic.Lin.ofGood _ _ true q3 false _ _ (Tropic.spot_intro q7 q18 3 q13 15 rfl rfl) (Tropic.Op.maxY q7 x q3)
                                             have q26 := Tropic.Op.ltNot q7 (Tropic.Step.zero q7) (Slot.t s)
                                             have q28 := fun (q25 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) q26 (Slot.t_pos s) (Tropic.Step.of_zero q7 (Slot.t s) true q25)
                                             have q30 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q7 q10 2) (Tropic.Op.oneRow q7)
                                             have q31 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q18 5 (1 / 2) 15 rfl rfl) _ _ (Tropic.spot_intro q7 q18 6 q15 15 rfl rfl) _ _ q30
                                             have q32 := Tropic.Lin.rzPlus _ _ _ q31 _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 7 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 8 _ 15 rfl rfl) _ _ (Tropic.spot_intro q7 q18 5
                                               (1 / 2) 15 rfl rfl) (@Tropic.Op.subRow q7 _ _))
                                             have q33 := Tropic.spot_intro q7 q18 8 (HPrime.log p) 15 rfl rfl
                                             have q34 := Tropic.spot_intro q7 q18 7 (Tropic.Op.sub q7 (1 / 2) (HPrime.log p)) 15 rfl rfl
                                             have q35 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q7 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                             have q38 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                                             have q40 := fun (q29 : ¬Tropic.Promo q7 true q15 (HPrime.log p)) => have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))
                                               (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q33 q29) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q34 q35) :); have q37 := (Tropic.Lin.plus _ _ _ _ _
                                               (Tropic.Lin.ofZero _ _ true q15 _ q32) _ q36 :); (Tropic.Lin.finish q7 q18 true q15 true (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q7 q18 6 q15 15 rfl rfl) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                   (Tropic.Pack.spot (Nat.pow 15 6)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot
                                                                                                   (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                   (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) q37 0 (@Tropic.checked q7 q18 _ 15 rfl rfl)
                                                                                                   (Tropic.Op.scalePos _ _ _ _ q38) :)
                                             have q41 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q40)
                                             have q44 := fun (q42 : Tropic.Good q7 false false q15) => Tropic.Op.scalePos _ _ _ _ q38 (Tropic.Step.of_zero _ _ true q42)
                                             let q45 := Tropic.Step.two q7
                                             have q48 := fun (q46 : ¬Tropic.Good q7 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) q26 (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q46)
                                             have q51 := fun (q49 : ¬Tropic.Good q7 true false (HPrime.log p)) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q40) (Tropic.Step.sign_cover _ _ q49)
                                             have q52 := Tropic.Step.prod_sign q7 (Slot.t s) (HPrime.log p) q3 rfl false false (Classical.byContradiction q48) (Classical.byContradiction q51)
                                             have q54 := fun (q24 : Tropic.Good q7 true true q3) => Tropic.Step.prod_nz q7 (Slot.t s) (HPrime.log p) q3 rfl q28 (Tropic.Step.cmp_link _ q45 _ _ q41 q44) (Tropic.Step.sign_zero _ _ q52 q24)
                                             have q56 := fun (q12 : ¬Tropic.Promo q7 true q3 q4) => have q21 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q18 1 q4 15 rfl rfl) q12 :); have q23 := (Tropic.Lin.plus _ _ _ _
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q21 (Tropic.Pack.spot (Nat.pow 15 3)) q22 :);
                                               (Tropic.Lin.finish q7 q18 true q3 true (Tropic.Pack.spot (Nat.pow 15 4)) (@Tropic.spot_intro q7 _ 4 q3 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 15 1))) (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q23) 0 (@Tropic.checked q7 q18 _ 15 rfl rfl) q54 :)
                                             have q58 := fun (q11 : ¬Tropic.Good q7 true false q4) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q56) (Tropic.Step.sign_cover _ _ q11)
                                             let q61 := q2.toSettings
                                             let q62 := Scale.v q61.u
                                             let q63 := q61.bar
                                             have q64 := @Iff.mp _ (¬Tropic.Cmp q7 q62 q63 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps _)))
                                             have q65 := Tropic.Step.cmp_link q7 (Scale.v q61.r) q63 q10 (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ q64)
                                             have q67 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzPlus q7 q18 _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 9 _ 15 rfl rfl) x _
                                               (Tropic.spot_intro q7 q18 2 x 15 rfl rfl) q4 _ (Tropic.spot_intro q7 q18 1 q4 15 rfl rfl) (@Tropic.Op.subRow q7 q4 x)) _ (Tropic.Lin.rzNeg _ _ _ q19))
                                             have q70 := Tropic.Lin.ofGood _ _ _ q13 false _ _ (Tropic.spot_intro q7 q18 4 q3 15 rfl rfl) q52
                                             have q74 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q9 q62) q16) q17)
                                             have q75 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q74)
                                             have q76 := Tropic.Mag.weak _ _ _ _ _ _ q33 _ _ (Tropic.spot_intro q7 q18 0 q10 15 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q61 p) hp) (Tropic.Step.cmp_link _ q45 _ _ q41 q44)
                                               (Tropic.Mag.rightMark _ _ _ _ q75)
                                             have q77 := Tropic.Mag.plus _ _ _ _ q76 _ (@Tropic.Mag.marked q7 q18 _ q16 _ (@Tropic.spot_intro q7 q18 13 _ 15 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q16 (Tropic.Mag.leftMark _ _ _ _ q74)))
                                             have q78 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofMul q7 q18 _ _ (@Tropic.spot_intro q7 q18 12 _ 15 rfl rfl) _ _ q33 q3 _
                                               (Tropic.spot_intro q7 q18 4 q3 15 rfl rfl) rfl (@Tropic.Step.prod_nz q7 _ _ q3 rfl q28 (Tropic.Step.cmp_link _ q45 _ _ q41 q44)))) _ q77
                                             have q79 := @Iff.mp _ (¬Tropic.Cmp q7 q62 q16 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                             have q80 := Tropic.spot_intro q7 q18 13 (Tropic.Step.cost q7 q16) 15 rfl rfl
                                             have q81 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q9 q62) q16) q17)
                                             have q82 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q7 q18 11 q16 15 rfl rfl) _ _ q80 (Tropic.Step.cost_lb q7 q16) (Tropic.Step.cmp_z _ _ _ _ q79) q81
                                             have q83 := Tropic.spot_intro q7 q18 12 (Slot.t s) 15 rfl rfl
                                             have q86 := Tropic.spot_intro q7 q18 10 (Tropic.Op.sub q7 (Slot.t s) q16) 15 rfl rfl
                                             have q87 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Slot.t s) q16)) (Tropic.Op.leSub q7 (Slot.t s) q16) (@And.right _ _ (@And.right _ _ hs))
                                             have q91 := fun (q84 : ¬Tropic.Promo q7 true (Slot.t s) q16) => have q85 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q18 11 q16 15 rfl rfl) q84 :);
                                               have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) q85 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Lin.ofGood _ _ _
                                               (Slot.t s) _ _ _ q86 q87) :); have q89 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q18 _ _ _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 10 _ 15 rfl rfl) q16 _
                                               (Tropic.spot_intro q7 q18 11 q16 15 rfl rfl) _ _ q83 (@Tropic.Op.subRow q7 _ q16))) _ q88 :);
                                               (Tropic.Lin.finish q7 q18 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 15 12)) q83 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot
                                                  (Nat.pow 15 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 15 10))))) q89 0 (@Tropic.checked q7 q18 _ 15 rfl rfl) (@Iff.mp _ _ q26 (Slot.t_pos s)) :)
                                             have q92 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q91)
                                             have q93 := Tropic.Mag.weak _ _ _ q45 _ _ q83 _ _ (Tropic.spot_intro q7 q18 11 q16 15 rfl rfl) q92 q28 q81
                                             have q97 := @Iff.mp _ (¬Tropic.Cmp q7 q17 q9 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                             have q98 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q7 q18 14 q9 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 15 _ 15 rfl rfl) (Tropic.Step.cost_lb q7 q9)
                                               (Tropic.Step.cmp_z _ _ _ _ q97) q81
                                             have q99 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q18 _ q9 _ (@Tropic.spot_intro q7 q18 15 _ 15 rfl rfl) (@Tropic.Mag.leftMark q7 _ q9 q62 q75)) _ q98
                                             have q100 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _ (Tropic.spot_intro q7 q18 0 q10 15 rfl rfl))) _ q99
                                             have q101 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q10 15 rfl rfl) _ _ (Tropic.spot_intro q7 q18 14 q9 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                               (@Params.gaps_d q2))) q65 _ q100 (@Tropic.checked q7 q18 _ 15 rfl rfl)
                                             have q102 := @Iff.mp _ (¬Tropic.Cmp q7 q16 q17 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                             have q103 := @Iff.mp _ (¬Tropic.Cmp q7 q62 q17 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                             have q104 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q7 q18 16 q17 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 17 _ 15 rfl rfl) (Tropic.Step.cost_lb q7 q17)
                                               (Tropic.Step.cmp_z _ _ _ _ q103) q81
                                             have q105 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q18 _ q17 _ (@Tropic.spot_intro q7 q18 17 _ 15 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q17 q74)) _ q104
                                             have q106 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _ (Tropic.spot_intro q7 q18 0 q10 15 rfl rfl))) _ q105
                                             have q107 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q10 15 rfl rfl) _ _ (Tropic.spot_intro q7 q18 16 q17 15 rfl rfl) q102 q65 _ q106 (@Tropic.checked q7 q18 _ 15 rfl rfl)
                                             have q115 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q56)
                                             have q118 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56)
                                             have q119 := Tropic.Step.prod_nz q7 (Slot.t s) (HPrime.log p) q3 rfl q28 (Tropic.Step.cmp_link _ q45 _ _ q41 q44)
                                             have q136 := fun (q1 : ¬Params.Width q2 q4) => have q60 := (fun (q5 : Tropic.Cmp q7 q9 q4 q10) => have q59 := (@And.intro (0 ≤ q4) (Scale.Mod q8 q4) (Classical.byContradiction q58) q5 :);
                                               (q1 q59 :) :); have q110 := (fun (q73 : Tropic.Cmp q7 q45 q4 q3) => have q94 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q18 _ q45 q4 _ (Tropic.spot_intro q7 q18 1 q4 15 rfl rfl) q3 _
                                               (Tropic.spot_intro q7 q18 4 q3 15 rfl rfl) q73 (@Tropic.Step.cmp_link q7 q45 q3 q4 (@Tropic.Step.promo_cmp q7 q3 q4 _ (Classical.byContradiction q56)) (@Tropic.Step.prod_nz q7 _ _ q3 rfl q28
                                               (Tropic.Step.cmp_link _ q45 _ _ q41 q44))) q81) _ q93 :); have q95 := (Tropic.Mag.plus _ _ _ _ q78 _ (Tropic.Mag.plus _ _ _ _ q82 _ q94) :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                               (Tropic.spot_intro q7 q18 0 q10 15 rfl rfl) _ _ (Tropic.spot_intro q7 q18 1 q4 15 rfl rfl) q60 q65 _ q95 (@Tropic.checked q7 q18 _ 15 rfl rfl) :); have q108 := (Tropic.Mag.joinOut _ _ _ _
                                               (Tropic.Mag.joinOut _ _ _ _ q96 q101) q107 :); have q109 := (Tropic.Mag.joinOut _ _ _ _ q108 (@Tropic.Mag.forceOut q7 q18 _ q17 q10 _ (Tropic.spot_intro q7 q18 0 q10 15 rfl rfl) q9 _
                                               (Tropic.spot_intro q7 q18 14 q9 15 rfl rfl) q97 q65 _ q100 (@Tropic.checked q7 q18 _ 15 rfl rfl)) :); (Tropic.Mag.finish _ _ q109 :) :); have q111 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                               (Tropic.spot_intro q7 q18 4 q3 15 rfl rfl) q110 :); have q117 := (fun (q72 : ¬Tropic.Cmp q7 q45 q4 q13) => have q112 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                               (Tropic.spot_intro q7 q18 3 q13 15 rfl rfl) q72 :); have q113 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q111 (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 15 3))) q112 :); have q114 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q18 _ q4 _ q19) _ q113 :); (Tropic.Lin.finish q7 q18 true q4 true (Tropic.Pack.spot (Nat.pow 15 1))
                                               (Tropic.spot_intro q7 q18 1 q4 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) q114 0
                                               (@Tropic.checked q7 q18 _ 15 rfl rfl) q115 :) :); have q121 := (fun (q71 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q4 x)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q117)
                                               (Tropic.Step.cmp_link _ q45 _ _ q118 q119) (Tropic.Op.maxComp q7 x q3 q71) :); have q122 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q121) :);
                                               have q123 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q7 q18 9 _ 15 rfl rfl) q122 :); have q124 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4)) q70 (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 15 9))) q123 :); have q128 := (fun (q125 : Tropic.Good q7 true true q13) => have q126 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q7 x q3) q125 :);
                                               (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q117) (Tropic.Step.cmp_link _ q45 _ _ q118 q119) q126 :) :); have q130 := (fun (q66 : ¬Tropic.Cmp q7 q45 q13 x) =>
                                               have q68 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q18 2 x 15 rfl rfl) q66 :); have q69 := (Tropic.Lin.plus _ _ _ _ _ q67 (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 15 2))) q68 :); (Tropic.Lin.finish q7 q18 true q13 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q7 q18 3 q13 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))
                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))))
                                               (Tropic.Lin.plus _ _ _ _ _ q69 _ q124) 0 (@Tropic.checked q7 q18 _ 15 rfl rfl) q128 :) :); have q131 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q117)
                                               (Tropic.Step.cmp_link _ q45 _ _ q118 q119) :); have q132 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q130) q131 :); have q133 := (Tropic.Mag.weak _ _ _ _ _ _
                                               (Tropic.spot_intro q7 q18 2 x 15 rfl rfl) _ _ (Tropic.spot_intro q7 q18 0 q10 15 rfl rfl) (@And.right _ _ hx) q132 (Tropic.Mag.rootMark q7 q9) :); have q134 := (Tropic.Mag.plus _ _ _ _ q133 _
                                               (@Tropic.Mag.plus q7 q18 q9 _ (@Tropic.Mag.weak q7 q18 q9 q45 q4 _ (Tropic.spot_intro q7 q18 1 q4 15 rfl rfl) q13 _ (Tropic.spot_intro q7 q18 3 q13 15 rfl rfl) (Classical.byContradiction q117)
                                               (Tropic.Step.cmp_link _ q45 _ _ q118 q119) (@Tropic.Mag.twoMark q7 q9)) _ (@Tropic.Mag.weak q7 q18 q9 q45 q13 _ (Tropic.spot_intro q7 q18 3 q13 15 rfl rfl) x _
                                               (Tropic.spot_intro q7 q18 2 x 15 rfl rfl) (Classical.byContradiction q130) q131 (@Tropic.Mag.twoMark q7 q9))) :); have q135 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                               (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q4 15 rfl rfl) q60 q65 _ q134 (@Tropic.checked q7 q18 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q135 :)
                                             exact Classical.byContradiction q136)
  have xw : x ≤ₐ[b.paper.sharp.v] w := by unfold w; (set_option backward.isDefEq.respectTransparency false in
                                                     rename_i qi1
                                                     let q2 := (paper b).toSettings
                                                     let q3 := Scale.v q2.sharp
                                                     let q4 := max x (Slot.t s * HPrime.log p)
                                                     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                     let q8 := Tropic.Step.two q7
                                                     let q9 := Tropic.Op.sub q7 q4 x
                                                     let q10 := max (x - q4) 0
                                                     let q11 := Tropic.Op.sub q7 q10 (x - q4)
                                                     let q12 : (Tropic.Basis q7) := { base := 17, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => x) (Tropic.fork q7 2 (fun h => q4) fun h => x - q4))
                                                                                        (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q11) fun h => q10) (Tropic.fork q7 6 (fun h => Tropic.Op.sub q7 q10 (Tropic.Step.zero q7)) fun h =>
                                                       Tropic.Step.zero q7)) }
                                                     have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q12 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q7 q12 1 x 17 rfl rfl) _ _ (Tropic.spot_intro q7 q12 2 q4 17 rfl rfl)
                                                       (Tropic.Op.subRow q7 q4 x)
                                                     have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 3 _ 17 rfl rfl) q4 _ (Tropic.spot_intro q7 q12 2 q4 17 rfl rfl) x _
                                                       (Tropic.spot_intro q7 q12 1 x 17 rfl rfl) (@Tropic.Op.subRow q7 x q4))
                                                     have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                                                     have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q12 q11 _ (@Tropic.spot_intro q7 q12 4 q11 17 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 3 _ 17 rfl rfl) q10 _
                                                       (@Tropic.spot_intro q7 q12 5 q10 17 rfl rfl) (@Tropic.Op.subRow q7 q10 _)) _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 6 _ 17 rfl rfl) _ _
                                                       (@Tropic.spot_intro q7 q12 7 _ 17 rfl rfl) q10 _ (@Tropic.spot_intro q7 q12 5 q10 17 rfl rfl) (@Tropic.Op.subRow q7 q10 _)))
                                                     have q17 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
                                                     have q18 := Tropic.spot_intro q7 q12 7 (Tropic.Step.zero q7) 17 rfl rfl
                                                     have q19 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q7)
                                                     have q20 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q18 (Tropic.Step.of_zero _ _ false q19)
                                                     have q21 := Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.spot (Nat.pow 17 7)) q20
                                                     have q23 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q7 q12 6 _ 17 rfl rfl) (@Tropic.Op.maxY q7 _ _)
                                                     have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (@Tropic.Lin.rzPlus q7 q12 _ q14 _ (@Tropic.Lin.radd q7 q12 q11 _ (Tropic.spot_intro q7 q12 4 q11 17 rfl rfl) _ _
                                                       (@Tropic.spot_intro q7 q12 3 _ 17 rfl rfl) q10 _ (Tropic.spot_intro q7 q12 5 q10 17 rfl rfl) (@Tropic.Op.subRow q7 q10 _)))
                                                     let q31 := Tropic.Step.one q7
                                                     let q33 := q2.bar
                                                     have q34 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q33 q31) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                     have q35 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q33 q31 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q34)
                                                     have q57 := fun (q1 : ¬AlmostLE q3 x q4) => have q32 := (fun (q30 : ¬Tropic.Cmp q7 q3 q31 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q30) :); have q36 := (Tropic.Step.cmp_link _ _ _ _
                                                       (Classical.byContradiction q32) q35 :); have q42 := (fun (q37 : ¬Tropic.Good q7 false false q11) => have q38 := (Tropic.Lin.ofGood _ _ false q10 true _ _
                                                       (@Tropic.spot_intro q7 q12 6 _ 17 rfl rfl) (@Tropic.Op.maxComp q7 _ _ q37) :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))
                                                       (Tropic.Lin.ofGood _ _ false q10 true _ _ q18 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q12 _ q10 _
                                                       (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 6 _ 17 rfl rfl) _ _ q18 q10 _ (Tropic.spot_intro q7 q12 5 q10 17 rfl rfl) (@Tropic.Op.subRow q7 q10 _))) _ q39 :);
                                                       (Tropic.Lin.finish q7 q12 false q10 true (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q7 q12 5 q10 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) q40 0 (@Tropic.checked q7 q12 _ 17 rfl rfl) q36 :) :); have q44 := (fun (q29 : Tropic.Cmp q7 q8 q10 q11) =>
                                                       Tropic.Step.cmp_link _ _ _ _ q29 q36 (Classical.byContradiction q42) :); have q45 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q12 4 q11 17 rfl rfl) q44 :);
                                                       have q49 := (fun (q26 : ¬Tropic.Cmp q7 q8 q10 q9) => have q28 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q12 0 q9 17 rfl rfl) q26 :);
                                                       have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 0)) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ _
                                                       (Tropic.Lin.ofZero _ _ false q10 _ q27) _ q46 :); (Tropic.Lin.finish q7 q12 false q10 true (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q7 q12 5 q10 17 rfl rfl)
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 2)))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 17 5)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) q47 0
                                                       (@Tropic.checked q7 q12 _ 17 rfl rfl) q36 :) :); have q52 := (fun (q25 : Tropic.Good q7 true true q9) => have q50 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxX q7 x
                                                       (Slot.t s * HPrime.log p)) q25 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q36 q50 :) :); have q54 := (fun (q5 : ¬Tropic.Cmp q7 q8 q9 q11) =>
                                                       have q22 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q12 4 q11 17 rfl rfl) q5 :); have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 17 4))) q22 (Tropic.Pack.spot (Nat.pow 17 6)) q23 :); (Tropic.Lin.finish q7 q12 true q9 true (Tropic.Pack.spot (Nat.pow 17 0)) (@Tropic.spot_intro q7 _ 0 q9 17 rfl rfl)
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot
                                                       (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot
                                                       (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot
                                                       (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot
                                                       (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))))) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))
                                                       (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q24) 0 (@Tropic.checked q7 q12 _ 17 rfl rfl) q52 :) :); have q55 := (Tropic.Step.cmp_link _ _ _ _
                                                       (Classical.byContradiction q49) q36 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q55 (Classical.byContradiction q42) :)
                                                     exact Classical.byContradiction q57)
  have aw : a ≤ₐ[b.paper.sharp.v] w := by (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1
                                           let q2 := (paper b).toSettings
                                           let q3 := Scale.v q2.sharp
                                           let q4 := max (a - w) 0
                                           have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                           let q7 := Tropic.Step.zero q6
                                           let q8 := Tropic.Op.sub q6 q4 q7
                                           let q9 := Tropic.Step.one q6
                                           let q10 : (Tropic.Basis q6) := { base := 29, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q7) fun h => q4)) (Tropic.fork q6 4
                                                                              (Tropic.fork q6 3 (fun h => max (a - x) 0) fun h => q9) (Tropic.fork q6 5 (fun h => a - w) fun h => w))) (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7
                                             (fun h => a) fun h => Tropic.Op.sub q6 q4 (a - w)) (Tropic.fork q6 9 (fun h => a - x) fun h => x)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Tropic.Op.sub q6 (max (a - x) 0) (a - x))
                                             fun h => x - w) (Tropic.fork q6 13 (fun h => Tropic.Op.sub q6 (max (x - w) 0) (x - w)) fun h => max (x - w) 0))) }
                                           have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 0 q8 29 rfl rfl) _ _ (Tropic.spot_intro q6 q10 1 q7 29 rfl rfl) _ _ (Tropic.spot_intro q6 q10 2 q4 29 rfl rfl)
                                             (Tropic.Op.subRow q6 q4 q7)
                                           have q12 := Tropic.Lin.ofZero _ _ false q4 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                           have q13 := Tropic.Lin.ofGood _ _ false q4 false _ _ (Tropic.spot_intro q6 q10 1 q7 29 rfl rfl) rfl
                                           let q15 := Tropic.Step.two q6
                                           have q16 := Tropic.spot_intro q6 q10 14 (max (x - w) 0) 29 rfl rfl
                                           have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 5 _ 29 rfl rfl) w _ (@Tropic.spot_intro q6 q10 6 w 29 rfl rfl) a _
                                             (@Tropic.spot_intro q6 q10 7 a 29 rfl rfl) (@Tropic.Op.subRow q6 a w))) _ (@Tropic.Lin.rzPlus q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 8 _ 29 rfl rfl) _ _
                                             (@Tropic.spot_intro q6 q10 5 _ 29 rfl rfl) q4 _ (Tropic.spot_intro q6 q10 2 q4 29 rfl rfl) (@Tropic.Op.subRow q6 q4 _)) _ (Tropic.Lin.rzNeg _ _ _ q11))
                                           have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 9 (a - x) 29 rfl rfl) _ _ (Tropic.spot_intro q6 q10 10 x 29 rfl rfl) _ _ (Tropic.spot_intro q6 q10 7 a 29 rfl rfl)
                                             (Tropic.Op.subRow q6 a x)
                                           have q20 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 11 _ 29 rfl rfl) _ _ (Tropic.spot_intro q6 q10 9
                                             (a - x) 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 3 _ 29 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                                           have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 12 (x - w) 29 rfl rfl) _ _ (Tropic.spot_intro q6 q10 6 w 29 rfl rfl) _ _ (Tropic.spot_intro q6 q10 10 x 29 rfl rfl)
                                             (Tropic.Op.subRow q6 x w)
                                           have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 13 _ 29 rfl rfl) _ _ (Tropic.spot_intro q6 q10 12
                                             (x - w) 29 rfl rfl) _ _ q16 (@Tropic.Op.subRow q6 _ _)))
                                           have q23 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q22)
                                           have q24 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q7)
                                           have q25 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q6 q10 1 q7 29 rfl rfl) q24
                                           let q29 := q2.bar
                                           have q30 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q29 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                           have q31 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q29 q9 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q30)
                                           have q39 := Tropic.spot_intro q6 q10 3 (max (a - x) 0) 29 rfl rfl
                                           have q46 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q6 q10 11 _ 29 rfl rfl) (Tropic.Op.maxX q6 (a - x) q7)
                                           have q48 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q6 q10 13 _ 29 rfl rfl) (Tropic.Op.maxX q6 (x - w) q7)
                                           have q64 := fun (q1 : ¬AlmostLE q3 a w) => have q28 := (fun (q27 : ¬Tropic.Cmp q6 q3 q9 q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q32 := (Tropic.Step.cmp_link _ _ _ _
                                             (Classical.byContradiction q28) q31 :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q10 4 q9 29 rfl rfl) _ _ (Tropic.spot_intro q6 q10 2 q4 29 rfl rfl)
                                             (Classical.byContradiction q28) q31 (Tropic.Mag.rootMark q6 q3) :); have q60 := (fun (q14 : Tropic.Cmp q6 q15 q4 q8) => have q34 := (fun (q26 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q4
                                             (a - w))) => Tropic.Step.cmp_link _ _ _ _ q14 q32 (Tropic.Op.maxComp q6 (a - w) q7 q26) :); have q35 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q34) :);
                                             have q36 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q6 q10 8 _ 29 rfl rfl) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 1)) q25 (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 29 8))) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q23) _ q37 :); have q45 := (fun (q40 : Tropic.Promo q6 true q8 (max
                                             (a - x) 0)) => have q41 := (Tropic.Step.cmp_link _ q15 _ _ (Tropic.Step.promo_cmp _ _ _ _ q40) (Tropic.Step.cmp_link _ _ _ _ q14 q32) :); have q43 := (Tropic.Mag.plus _ _ _ _ q42 _
                                             (@Tropic.Mag.plus q6 q10 q3 _ (@Tropic.Mag.weak q6 q10 q3 q15 q4 _ (Tropic.spot_intro q6 q10 2 q4 29 rfl rfl) q8 _ (Tropic.spot_intro q6 q10 0 q8 29 rfl rfl) q14 q32
                                             (@Tropic.Mag.twoMark q6 q3)) _ (@Tropic.Mag.weak q6 q10 q3 q15 q8 _ (Tropic.spot_intro q6 q10 0 q8 29 rfl rfl) _ _ q39 (Tropic.Step.promo_cmp _ _ _ _ q40) (Tropic.Step.cmp_link _ _ _ _ q14 q32)
                                             (@Tropic.Mag.twoMark q6 q3))) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q6 q10 4 q9 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) ax) q41 _ q43
                                             (@Tropic.checked q6 q10 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :) :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))
                                             (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q39 q45) (Tropic.Pack.spot (Nat.pow 29 11)) q46 :); have q53 := (fun (q51 : Tropic.Good q6 true true q8) => have q52 := (Tropic.Step.sign_zero _ q8
                                             (Tropic.Op.maxY q6 (a - w) q7) q51 :); (Tropic.Step.cmp_link _ _ _ _ q14 q32 q52 :) :); have q55 := (fun (q17 : ¬Tropic.Promo q6 true q8 (max (x - w) 0)) => have q49 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q16 q17) (Tropic.Pack.spot (Nat.pow 29 13)) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ q38 _
                                             (Tropic.Lin.plus _ _ _ _ _ q47 _ q49) :); (Tropic.Lin.finish q6 q10 true q8 true (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.spot_intro q6 q10 0 q8 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 29 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))
                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))))
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))
                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))))
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))))
                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))))))))
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))
                                             (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))) (Tropic.Pack.spot (Nat.pow 29 13))))) q50 0
                                             (@Tropic.checked q6 q10 _ 29 rfl rfl) q53 :) :); have q56 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q55) :); have q57 := (Tropic.Step.cmp_link _ q15 _ _ q56
                                             (Tropic.Step.cmp_link _ _ _ _ q14 q32) :); have q58 := (Tropic.Mag.plus _ _ _ _ q42 _ (@Tropic.Mag.plus q6 q10 q3 _ (@Tropic.Mag.weak q6 q10 q3 q15 q4 _
                                             (Tropic.spot_intro q6 q10 2 q4 29 rfl rfl) q8 _ (Tropic.spot_intro q6 q10 0 q8 29 rfl rfl) q14 q32 (@Tropic.Mag.twoMark q6 q3)) _ (@Tropic.Mag.weak q6 q10 q3 q15 q8 _
                                             (Tropic.spot_intro q6 q10 0 q8 29 rfl rfl) _ _ q16 q56 (Tropic.Step.cmp_link _ _ _ _ q14 q32) (@Tropic.Mag.twoMark q6 q3))) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _
                                             (Tropic.spot_intro q6 q10 4 q9 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) xw) q57 _ q58 (@Tropic.checked q6 q10 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :) :);
                                             have q61 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q10 0 q8 29 rfl rfl) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 1)) q13
                                             (Tropic.Pack.spot (Nat.pow 29 0)) q61 :); (Tropic.Lin.finish q6 q10 false q4 false (Tropic.Pack.spot (Nat.pow 29 2)) (@Tropic.spot_intro _ _ 2 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                          (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q62) 0
                                                                                          (@Tropic.checked q6 q10 _ 29 rfl rfl) q32 :)
                                           exact Classical.byContradiction q64)
  have ex : (b.paper.ey s p w).comp (b.paper.vy p x w 1) = b.paper.ey s p x := by
    rw [b.paper.ey_vy hs hp (hx.pass hw xw),
      b.paper.verY_one hs hp b.paper.valid_canon,Hom.id_comp]
  have cx : (b.paper.cut p w a).comp (b.paper.vy p x w 1) = b.paper.cut p x a := by
    rw [← b.cut_comp hp hx ha ax hw xw,Hom.comp_assoc,b.cut_vy hp hw hx xw,Hom.comp_id]
  rw [← ex, ← cx,← Hom.comp_assoc,Hom.preimage_comp,Hom.preimage_comp]
  congr 1

  have seat : b.paper.Seat e := by (set_option backward.isDefEq.respectTransparency false in
                                    rename_i qi1
                                    let q2 := (paper b).toParams
                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                    let q6 := Tropic.Step.two q5
                                    let q7 : (Hy ℝ) := hintCast (hnatCast e)
                                    let q8 := q7 * HPrime.log p
                                    let q9 := q2.toSettings
                                    let q10 : (Hy ℝ) := hnatCast q9.n
                                    let q11 := q8 / q10
                                    let q12 := Tropic.Step.one q5
                                    have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    let q14 := Tropic.Op.inv q5 2
                                    let q15 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => a - Params.fare q2 p (hnatCast e)) (Tropic.fork q5 1 (fun h => q12) fun h => q7))
                                                                       (Tropic.fork q5 3 (fun h => Tropic.Op.inv q5 q10) (Tropic.fork q5 4 (fun h => q7 / q10) fun h => HPrime.log p))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q8)
                                      (Tropic.fork q5 7 (fun h => q11) fun h => a)) (Tropic.fork q5 9 (fun h => 1 / 2) (Tropic.fork q5 10 (fun h => q14) fun h => Tropic.Op.sub q5 (1 / 2) (HPrime.log p)))) }
                                    have q16 := Tropic.spot_intro q5 q15 0 (a - Params.fare q2 p (hnatCast e)) 19 rfl rfl
                                    have q17 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro q5 q15 7 q11 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 8 a 19 rfl rfl) (Tropic.Op.subRow q5 a q11)
                                    have q18 := Tropic.Lin.ofZero _ _ false q11 _ (Tropic.Lin.rzNeg _ _ _ q17)
                                    let q20 := q9.bar
                                    have q21 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q9.u) q20 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q9)))
                                    have q22 := Tropic.Step.cmp_link q5 (Scale.v q9.r) q20 q12 (@And.right _ _ (@Settings.on_r q9)) (Tropic.Step.cmp_z _ _ _ _ q21)
                                    let q24 := Scale.v (Params.d q2)
                                    have q28 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q5 q12 2) (Tropic.Op.oneRow q5)
                                    have q29 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q15 9 (1 / 2) 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 10 q14 19 rfl rfl) _ _ q28
                                    have q30 := Tropic.Lin.rzPlus _ _ _ q29 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 11 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 5 _ 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 9
                                      (1 / 2) 19 rfl rfl) (@Tropic.Op.subRow q5 _ _))
                                    have q31 := Tropic.spot_intro q5 q15 5 (HPrime.log p) 19 rfl rfl
                                    have q32 := Tropic.spot_intro q5 q15 11 (Tropic.Op.sub q5 (1 / 2) (HPrime.log p)) 19 rfl rfl
                                    have q33 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q5 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                    have q36 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
                                    have q38 := fun (q27 : ¬Tropic.Promo q5 true q14 (HPrime.log p)) => have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q31 q27)
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q32 q33) :); have q35 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q30) _ q34 :);
                                      (Tropic.Lin.finish q5 q15 true q14 true (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.spot_intro q5 q15 10 q14 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                         (Tropic.Pack.spot (Nat.pow 19 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 10)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11))
                                         (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 19 11))))) q35 0 (@Tropic.checked q5 q15 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q36) :)
                                    have q39 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q38)
                                    have q42 := fun (q40 : Tropic.Good q5 false false q14) => Tropic.Op.scalePos _ _ _ _ q36 (Tropic.Step.of_zero _ _ true q40)
                                    let q45 := Scale.v q9.sharp
                                    have q46 := @Iff.mp _ (¬Tropic.Cmp q5 q45 q10 (hnatCast q9.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q9))
                                    have q48 := fun (q44 : Tropic.Good q5 false false (Tropic.Op.inv q5 q10)) => have q47 := (Iff.mp (@Tropic.Step.inv_good q5 q10 _ rfl _ _) q44 :); (Tropic.Step.cmp_z _ _ _ _ q46 q47 :)
                                    have q57 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q15 10 q14 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q12 19 rfl rfl) _ _ q36
                                    have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q5 q15 _ q29 2) _ (@Tropic.Lin.rzTimes q5 q15 _ (@Tropic.Lin.radd q5 q15 _ _ q32 _ _ q31 _ _ (Tropic.spot_intro q5 q15 9 (1 / 2) 19 rfl rfl)
                                      (@Tropic.Op.subRow q5 _ _)) 2)
                                    have q59 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q57 _ q58)
                                    have q61 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (@Tropic.Lin.ofGood q5 q15 _ q12 _ _ _ q32 q33) 2
                                    have q64 := fun (q56 : ¬Tropic.Cmp q5 q6 q12 (HPrime.log p)) => have q60 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))
                                      (Tropic.Lin.ofSmall _ _ true _ true _ _ q31 q56) 2 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ q59 _ (Tropic.Lin.plus _ _ _ _ _ q60 _ q61) :);
                                      (Tropic.Lin.finish q5 q15 true q12 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q5 q15 1 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                         (Tropic.Pack.spot (Nat.pow 19 10)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
                                         (Tropic.Pack.spot (Nat.pow 19 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 10)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 19 5))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) 2))) q62 0 (@Tropic.checked q5 q15 _ 19 rfl rfl) (Tropic.Step.pos_one q5) :)
                                    have q65 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q12 19 rfl rfl) _ _ q31 (Classical.byContradiction q64) q22 (Tropic.Mag.twoMark q5 q24)
                                    have q74 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q15 1 q12 19 rfl rfl)
                                    have q76 := Tropic.Mag.ofUnit _ _ q45 _ q74
                                    have q81 := @Iff.mp _ (¬Tropic.Cmp q5 q45 q12 (a - Params.fare q2 p (hnatCast e))) (@Iff.refl _) he
                                    have q82 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))))) 19 rfl rfl
                                    have q84 := fun (q1 : ¬Params.Seat q2 e) => have q26 := (fun (q23 : Tropic.Good q5 false false q7) => Tropic.Step.cmp_z q5 q24 (q7 / q10) q12 q1 (@Tropic.Step.prod_left q5 q7 _ _
                                      (@Tropic.Op.divRow q5 q7 q10) q23) :); have q43 := (Tropic.Step.prod_nz q5 q7 (HPrime.log p) q8 rfl q26 (Tropic.Step.cmp_link _ q6 _ _ q39 q42) :); have q49 := (Tropic.Step.prod_nz _ q8 _ q11
                                      (Tropic.Op.divRow q5 q8 q10) q43 q48 :); have q53 := (Tropic.Mag.ofUnit _ _ q24 _ (@Tropic.Mag.negUnit q5 q15 _ (@Tropic.Mag.ofMul q5 q15 q7 _ (@Tropic.spot_intro q5 q15 2 q7 19 rfl rfl) _ _ q31 q8 _
                                      (@Tropic.spot_intro q5 q15 6 q8 19 rfl rfl) rfl q43)) :); have q54 := (Tropic.Mag.ofUnit _ _ q24 _ (@Tropic.Mag.negUnit q5 q15 _ (@Tropic.Mag.ofMul q5 q15 q8 _
                                      (@Tropic.spot_intro q5 q15 6 q8 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 3 _ 19 rfl rfl) q11 _ (Tropic.spot_intro q5 q15 7 q11 19 rfl rfl) (Tropic.Op.divRow q5 q8 q10) q49)) :); have q68 := (fun
                                      (q19 : Tropic.Cmp q5 q6 q11 a) => have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 8 a 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q12 19 rfl rfl) (@And.right _ _ ha)
                                      (Tropic.Step.cmp_link _ _ _ _ q19 q49) (Tropic.Mag.rootMark q5 q24) :); have q51 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q15 _ _ (@Tropic.Mag.ofMul q5 q15 q7 _
                                      (@Tropic.spot_intro q5 q15 2 q7 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 3 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 4 _ 19 rfl rfl) (@Tropic.Op.divRow q5 q7 q10)
                                      (@Tropic.Step.cmp_z q5 _ _ q12 q1))) _ q50 :); have q52 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q15 _ _ (@Tropic.Mag.ofOne q5 q15 _ (Tropic.spot_intro q5 q15 1 q12 19 rfl rfl))) _ q51 :);
                                      have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 7 q11 19 rfl rfl) _ _ (Tropic.spot_intro q5 q15 8 a 19 rfl rfl) q19 q49 (Tropic.Mag.twoMark q5 q24) :);
                                      have q66 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q53 _ q54) _ (Tropic.Mag.plus _ _ _ _ q55 _ q65) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                      (Tropic.spot_intro q5 q15 1 q12 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 4 _ 19 rfl rfl) q1 q22 _ (Tropic.Mag.plus _ _ _ _ q52 _ q66) (@Tropic.checked q5 q15 _ 19 rfl rfl) :);
                                      (Tropic.Mag.finish _ _ q67 :) :); have q69 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q15 8 a 19 rfl rfl) q68 :); have q72 := (fun (q3 : ¬Tropic.Cmp q5 q6 q11
                                      (a - Params.fare q2 p (hnatCast e))) => have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q69 (Tropic.Pack.spot (Nat.pow 19 0))
                                      (Tropic.Lin.ofSmall _ _ false _ false _ _ q16 q3) :); (Tropic.Lin.finish q5 q15 false q11 true (Tropic.Pack.spot (Nat.pow 19 7)) (@Tropic.spot_intro q5 _ 7 q11 19 rfl rfl) (Tropic.Pack.plus
                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q70) 0 (@Tropic.checked q5 q15 _ 19 rfl rfl) q49 :) :);
                                      have q73 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) q49 :); have q75 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q15 q45 _ (@Tropic.Mag.ofMul q5 q15 q7 _
                                      (@Tropic.spot_intro q5 q15 2 q7 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 3 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 4 _ 19 rfl rfl) (@Tropic.Op.divRow q5 q7 q10)
                                      (@Tropic.Step.cmp_z q5 q24 _ q12 q1))) _ (@Tropic.Mag.strong q5 q15 q45 q24 q12 _ (Tropic.spot_intro q5 q15 1 q12 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 4 _ 19 rfl rfl) q1 q22) :);
                                      have q77 := (Tropic.Mag.ofUnit _ _ q45 _ (@Tropic.Mag.negUnit q5 q15 _ (@Tropic.Mag.ofMul q5 q15 q7 _ (@Tropic.spot_intro q5 q15 2 q7 19 rfl rfl) _ _ q31 q8 _
                                      (@Tropic.spot_intro q5 q15 6 q8 19 rfl rfl) rfl q43)) :); have q78 := (Tropic.Mag.ofUnit _ _ q45 _ (@Tropic.Mag.negUnit q5 q15 _ (@Tropic.Mag.ofMul q5 q15 q8 _
                                      (@Tropic.spot_intro q5 q15 6 q8 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 3 _ 19 rfl rfl) q11 _ (Tropic.spot_intro q5 q15 7 q11 19 rfl rfl) (Tropic.Op.divRow q5 q8 q10) q49)) :);
                                      have q79 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q77 _ q78) _ (@Tropic.Mag.plus q5 q15 q45 _ (@Tropic.Mag.weak q5 q15 q45 q6 q11 _ (Tropic.spot_intro q5 q15 7 q11 19 rfl rfl) _ _ q16
                                      (Classical.byContradiction q72) q49 (@Tropic.Mag.twoMark q5 q45)) _ (@Tropic.Mag.weak q5 q15 q45 q6 q12 _ (Tropic.spot_intro q5 q15 1 q12 19 rfl rfl) _ _ q31 (Classical.byContradiction q64) q22
                                      (@Tropic.Mag.twoMark q5 q45))) :); have q80 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q76 _ q75) _ q79 :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _
                                      (Tropic.spot_intro q5 q15 1 q12 19 rfl rfl) q81 q73 _ q80 q82 :); (Tropic.Mag.finish _ _ q83 :)
                                    exact Classical.byContradiction q84)
  have k := b.fy hs hp .canon
  have split := k.down_sup (b.syncU.prefix_split hs hp (b.width ha) (b.near_eq he) hh (b.near_le g))
  rw [b.pow_down hs hp b.paper.valid_canon (b.seat seat), ← b.rollY hs hp b.paper.valid_canon,
    ← split, (b.sends_ey hs hp hw).preimage (b.ff (b.slim hw) hp) k
      (b.syncL.ey_eq hs hp (b.width hw) (by unfold w; (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1
                                                       let q2 := Scale.v z.sharp
                                                       let q3 := Slot.t s * HPrime.log p
                                                       let q4 := max x q3
                                                       have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                       let q8 := Tropic.Step.two q7
                                                       let q9 := Tropic.Op.sub q7 q4 q3
                                                       let q10 := q3 - q4
                                                       let q11 := max q10 0
                                                       let q12 := Tropic.Op.sub q7 q11 q10
                                                       let q13 : (Tropic.Basis q7) := { base := 17, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q3) (Tropic.fork q7 2 (fun h => q4) fun h => q10))
                                                                                          (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q12) fun h => q11) (Tropic.fork q7 6 (fun h => Tropic.Op.sub q7 q11 (Tropic.Step.zero q7)) fun h =>
                                                         Tropic.Step.zero q7)) }
                                                       have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q3 17 rfl rfl) _ _ (Tropic.spot_intro q7 q13 2 q4 17 rfl rfl)
                                                         (Tropic.Op.subRow q7 q4 q3)
                                                       have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 3 q10 17 rfl rfl) _ _ (Tropic.spot_intro q7 q13 2 q4 17 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q3 17 rfl rfl)
                                                         (Tropic.Op.subRow q7 q3 q4)
                                                       have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.rzNeg _ _ _ q15)
                                                       have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 4 q12 17 rfl rfl) _ _ (Tropic.spot_intro q7 q13 3 q10 17 rfl rfl) _ _ (Tropic.spot_intro q7 q13 5 q11 17 rfl rfl)
                                                         (Tropic.Op.subRow q7 q11 q10)
                                                       have q18 := Tropic.Lin.rzPlus _ _ _ q17 _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 6 _ 17 rfl rfl) _ _
                                                         (@Tropic.spot_intro q7 q13 7 _ 17 rfl rfl) q11 _ (Tropic.spot_intro q7 q13 5 q11 17 rfl rfl) (@Tropic.Op.subRow q7 q11 _)))
                                                       have q19 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q18)
                                                       have q20 := Tropic.spot_intro q7 q13 7 (Tropic.Step.zero q7) 17 rfl rfl
                                                       have q21 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q7)
                                                       have q22 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q20 (Tropic.Step.of_zero _ _ false q21)
                                                       have q23 := Tropic.Lin.plus _ _ _ _ _ q19 (Tropic.Pack.spot (Nat.pow 17 7)) q22
                                                       have q25 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q7 q13 6 _ 17 rfl rfl) (Tropic.Op.maxY q7 q10 (Tropic.Step.zero q7))
                                                       let q32 := Tropic.Step.one q7
                                                       let q34 := (paper b).toSettings
                                                       let q35 := q34.bar
                                                       have q36 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q34.u) q35 q32) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps _)))
                                                       have q37 := Tropic.Step.cmp_link q7 (Scale.v q34.r) q35 q32 (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ q36)
                                                       have q60 := fun (q1 : ¬AlmostLE q2 q3 q4) => have q33 := (fun (q31 : ¬Tropic.Cmp q7 q2 q32 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q31) :); have q38 := (Tropic.Step.cmp_link _ _ _ _
                                                         (Classical.byContradiction q33) q37 :); have q45 := (fun (q39 : ¬Tropic.Good q7 false false q12) => have q40 := (Tropic.Op.maxComp q7 q10 (Tropic.Step.zero q7) q39 :);
                                                         have q41 := (Tropic.Lin.ofGood _ _ false q11 true _ _ (@Tropic.spot_intro q7 q13 6 _ 17 rfl rfl) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 17 7))) (Tropic.Lin.ofGood _ _ false q11 true _ _ q20 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ _
                                                         (@Tropic.Lin.ofZero q7 q13 _ q11 _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 6 _ 17 rfl rfl) _ _ q20 q11 _ (Tropic.spot_intro q7 q13 5 q11 17 rfl rfl)
                                                         (@Tropic.Op.subRow q7 q11 _))) _ q42 :); (Tropic.Lin.finish q7 q13 false q11 true (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q7 q13 5 q11 17 rfl rfl) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) q43 0 (@Tropic.checked q7 q13 _ 17 rfl rfl) q38 :) :); have q47 := (fun
                                                         (q30 : Tropic.Cmp q7 q8 q11 q12) => Tropic.Step.cmp_link _ _ _ _ q30 q38 (Classical.byContradiction q45) :); have q48 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                         (Tropic.spot_intro q7 q13 4 q12 17 rfl rfl) q47 :); have q52 := (fun (q28 : ¬Tropic.Cmp q7 q8 q11 q9) => have q29 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                         (Tropic.spot_intro q7 q13 0 q9 17 rfl rfl) q28 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 0)) q29 (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 17 4))) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q13 _ q11 _ (@Tropic.Lin.rzPlus q7 q13 _ (Tropic.Lin.rzNeg _ _ _ q14) _
                                                         (@Tropic.Lin.rzPlus q7 q13 _ (Tropic.Lin.rzNeg _ _ _ q15) _ q17))) _ q49 :); (Tropic.Lin.finish q7 q13 false q11 true (Tropic.Pack.spot (Nat.pow 17 5))
                                                         (Tropic.spot_intro q7 q13 5 q11 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0))
                                                         (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4))
                                                         (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 17 4))))) q50 0 (@Tropic.checked q7 q13 _ 17 rfl rfl) q38 :) :); have q55 := (fun (q27 : Tropic.Good q7 true true q9) => have q53 := (Tropic.Step.sign_zero _ _
                                                         (Tropic.Op.maxY q7 x q3) q27 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q38 q53 :) :); have q57 := (fun (q5 : ¬Tropic.Cmp q7 q8 q9 q12) =>
                                                         have q24 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q13 4 q12 17 rfl rfl) q5 :); have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 17 4))) q24 (Tropic.Pack.spot (Nat.pow 17 6)) q25 :); (Tropic.Lin.finish q7 q13 true q9 true (Tropic.Pack.spot (Nat.pow 17 0)) (@Tropic.spot_intro q7 _ 0 q9 17 rfl rfl)
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot
                                                         (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot
                                                         (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot
                                                         (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot
                                                         (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))))) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))
                                                         (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q26) 0 (@Tropic.checked q7 q13 _ 17 rfl rfl) q55 :) :); have q58 := (Tropic.Step.cmp_link _ _ _ _
                                                         (Classical.byContradiction q52) q38 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q58 (Classical.byContradiction q45) :)
                                                       exact Classical.byContradiction q60))),
    z.ey_prefix_eq hs hp (b.width hw) (b.width ha) (b.near_le aw) (b.near_eq he) hh (b.near_le g),
    b.down_read hp hw ha aw]

end Span

end OAI.NumberTheory.RankCircuits.Square
