-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Rebase.BillBase
public import OAI.NumberTheory.EllipticRank.HX.Spell

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open OAI.NumberTheory.RankCircuits.HX.Obj

namespace Plates
variable (z : Plates true)
variable {X Y Z : z.C.Obj}

/-- Adapted from Flux/Charge. -/
theorem spell_rule {f : X ⟶ₕ Y} (p : Spell f) (U : X.Sub) (V : Y.Sub) :
    z.height (U ⊓ f.preimage V).zone + z.height (f.image U ⊔ V).zone ≤
      z.height U.zone + z.height V.zone := by
  obtain ⟨u,h,rfl⟩ := p
  rw [Sub.zone_inf,Sub.zone_sup,h.zone_image,h.zone_preimage]
  have e : U.zone ⊓ X.num.whereIn u V.zone = U.zone.whereIn u V.zone := by
    ext x
    simp
    exact fun hx _ => U.hi hx
  rw [sup_assoc,sup_eq_right.mpr V.lo,e]
  exact z.Q.ht_whereIn_plain ..

theorem segment_rule {f : X ⟶ₕ Z} {g : Y ⟶ₕ Z} {i : X ⟶ₕ Y}
    (p : Spell i) (e : g.comp i = f) {L U : Z.Sub} (h : L ≤ U)
    {B : X.Sub} (r : f.image B = U) :
    z.height (f.preimage L ⊓ B).zone - z.height B.zone ≤
      z.height (g.preimage L).zone - z.height (g.preimage U).zone := by
  have gen : i.image B ⊔ g.preimage L = g.preimage U := by
    refine le_antisymm (sup_le ?_ (g.preimage_mono h)) ?_
    · rw [← Hom.image_le,← Hom.image_comp,e,r]
    · rw [← r,← e,Hom.image_comp,Hom.preimage_image,sup_comm g.ker]
      exact sup_le_sup le_rfl (g.ker_le_preimage _)
  have s := z.spell_rule p B (g.preimage L)
  rw [gen, ← Hom.preimage_comp, e, inf_comm] at s
  linarith

theorem columns_rule {f : X ⟶ₕ Z} {g : X ⟶ₕ Z} {i : X ⟶ₕ X}
    (p : Spell i) (e : g.comp i = f) (r : f.Surjective) {L U : Z.Sub}
    (w : Z.Sub) (h : w ≤ L) :
    z.height (g.preimage L).zone - z.height (g.preimage U).zone ≤
      z.height (f.preimage L).zone - z.height (f.preimage U).zone +
      (z.height (g.preimage w).zone - z.height (f.preimage w).zone) := by
  have a := z.segment_rule p e h (r.image_preimage L)
  rw [inf_eq_left.mpr (f.preimage_mono h)] at a
  have b := z.segment_rule p e (le_top (a := U)) (r.image_preimage _)
  rw [Hom.preimage_top,Hom.preimage_top,inf_top_eq] at b
  linarith

variable [z.G.Small Quota]
variable (c : Quote) (f : z.Cart)

abbrev emitCart := z.emitCols c.s c.x c.y f

theorem emitCart_last :
    (z.emitCart c f).comp (Hom.inr ..) = z.ev c.s c.y := by
  ext
  simp [emitCart,emitCols]

theorem emitCart_surj [Rooted z] (hs : z.Live c.s) (hy : z.Wide c.y) :
    (z.emitCart c f).Surjective := by
  intro _ x
  obtain ⟨y,rfl⟩ := z.ev_surj hs hy.width (by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := z.toParams
                                               let q3 := q2.toSettings
                                               let q4 := Scale.v q3.G
                                               have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                               let q8 := Tropic.Step.two q7
                                               let q9 := Params.floorWide q2
                                               let q10 := Tropic.Step.one q7
                                               let q11 := Tropic.Op.sub q7 q9 q10
                                               let q12 := Slot.mu (Quote.s c) - Quote.y c
                                               let q13 := max q12 0
                                               let q14 := Slot.t (Quote.s c)
                                               have q15 := Tropic.Op.subRow q7 (q14 * Slot.ell (Quote.s c)) (Quote.y c)
                                               let q16 := Tropic.Step.zero q7
                                               let q17 := HB.ell (Slot.I (Quote.s c))
                                               let q18 := Tropic.Op.sub q7 q10 q17
                                               let q19 := Params.slotCap q2
                                               have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               let q21 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Op.sub q7 q13 q16) fun h => q16) (Tropic.fork q7 2
                                                                                  (fun h => q13) (Tropic.fork q7 3 (fun h => q12) fun h => Quote.y c))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q14 * Slot.ell (Quote.s c))
                                                                                  (Tropic.fork q7 6 (fun h => Tropic.Op.sub q7 q13 q12) fun h => Tropic.Op.sub q7 q9 (Quote.y c))) (Tropic.fork q7 8 (fun h => q9) (Tropic.fork q7 9 (fun h =>
                                                                                  q18) fun h => q17)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q10) fun h => q11) (Tropic.fork q7 13 (fun h =>
                                                 Tropic.Op.sub q7 q14 q19) (Tropic.fork q7 14 (fun h => q19) fun h => q14))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => Tropic.Step.cost q7 q19) (Tropic.fork q7 17 (fun h => Scale.v
                                                 (Scale.of 2 Scale.instBot._proof_1)) fun h => 2)) (Tropic.fork q7 19 (fun h => Tropic.Op.sub q7 (Scale.v ⊥) 2) (Tropic.fork q7 20 (fun h => Scale.v ⊥) fun h => Tropic.Op.sub q7 (Scale.v ⊥)
                                                 (Scale.v (Scale.of 2 Scale.instBot._proof_1)))))) }
                                               have q22 := Tropic.spot_intro q7 q21 4 (Quote.y c) 23 rfl rfl
                                               have q23 := Tropic.spot_intro q7 q21 5 (q14 * Slot.ell (Quote.s c)) 23 rfl rfl
                                               have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q21 3 q12 23 rfl rfl) _ _ q22 _ _ q23 q15
                                               have q25 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q21 6 _ 23 rfl rfl) _ _ (Tropic.spot_intro q7 q21 3 q12 23 rfl rfl) _ _ (Tropic.spot_intro q7 q21 2 q13 23 rfl rfl)
                                                 (Tropic.Op.subRow q7 q13 q12)
                                               have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q24) _ q25
                                               have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 q18 _ (@Tropic.spot_intro q7 q21 9 q18 23 rfl rfl) q17 _
                                                 (@Tropic.spot_intro q7 q21 10 q17 23 rfl rfl) q10 _ (@Tropic.spot_intro q7 q21 11 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q17))) _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 q11 _
                                                 (@Tropic.spot_intro q7 q21 12 q11 23 rfl rfl) q10 _ (@Tropic.spot_intro q7 q21 11 q10 23 rfl rfl) q9 _ (@Tropic.spot_intro q7 q21 8 q9 23 rfl rfl) (@Tropic.Op.subRow q7 q9 q10)))
                                               have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 7 _ 23 rfl rfl) _ _ q22 q9 _ (@Tropic.spot_intro q7 q21 8 q9 23 rfl rfl)
                                                 (@Tropic.Op.subRow q7 q9 _)) _ q27
                                               have q29 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q28)
                                               have q32 := fun (q30 : ¬Tropic.Good q7 true false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q7 true true q17) (Tropic.Op.ltNot q7 q16 q17) (HB.ell_pos (Slot.I (Quote.s c)))
                                                 (Tropic.Step.sign_cover _ _ q30)
                                               have q33 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q21 10 q17 23 rfl rfl) (Classical.byContradiction q32)
                                               have q35 := @Iff.mp _ (¬Tropic.Cmp q7 q19 q9 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                               let q36 := Scale.v q3.u
                                               let q37 := q3.bar
                                               have q38 := @Iff.mp _ (¬Tropic.Cmp q7 q36 q37 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                               have q39 := Tropic.Step.cmp_link q7 (Scale.v q3.r) q37 q10 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q38)
                                               have q42 := fun (q40 : Tropic.Good q7 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q7 true true q14) (Tropic.Op.ltNot q7 q16 q14) (Slot.t_pos (Quote.s c))
                                                 (Tropic.Step.of_zero q7 q14 true q40)
                                               have q45 := fun (q43 : Tropic.Good q7 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q7 true true q17) (Tropic.Op.ltNot q7 q16 q17) (HB.ell_pos (Slot.I (Quote.s c)))
                                                 (Tropic.Step.of_zero q7 q17 true q43)
                                               have q46 := Tropic.Step.prod_nz q7 q14 q17 (q14 * Slot.ell (Quote.s c)) rfl q42 q45
                                               have q47 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q21 15 q14 23 rfl rfl) _ _ (Tropic.spot_intro q7 q21 10 q17 23 rfl rfl) _ _ q23 rfl q46
                                               have q48 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q21 16 _ 23 rfl rfl) (Tropic.Mag.rootMark q7 q19)
                                               have q49 := Tropic.Mag.ofUnit _ _ q19 _ q47
                                               have q50 := @Iff.mp _ (¬Tropic.Cmp q7 q36 q19 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                               have q51 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q21 14 q19 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 16 _ 23 rfl rfl) (Tropic.Step.cost_lb q7 q19)
                                                 (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q7 q19)
                                               have q52 := Tropic.spot_intro q7 q21 17 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 23 rfl rfl
                                               have q54 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q21 18 2 23 rfl rfl) _ _ (Tropic.spot_intro q7 q21 11 q10 23 rfl rfl) _ _ (Tropic.Op.castRow q7 2)
                                               have q55 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 q18 _ (@Tropic.spot_intro q7 q21 9 q18 23 rfl rfl) q17 _
                                                 (Tropic.spot_intro q7 q21 10 q17 23 rfl rfl) q10 _ (Tropic.spot_intro q7 q21 11 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q17))) 2
                                               have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 19 _ 23 rfl rfl) _ _ (Tropic.spot_intro q7 q21 18 2 23 rfl rfl) _ _
                                                 (@Tropic.spot_intro q7 q21 20 _ 23 rfl rfl) (@Tropic.Op.subRow q7 _ _))) _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 21 _ 23 rfl rfl) _ _ q52 _ _
                                                 (@Tropic.spot_intro q7 q21 20 _ 23 rfl rfl) (@Tropic.Op.subRow q7 _ _))
                                               have q57 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q54 _ q55) _ q56
                                               have q60 := fun (q58 : ¬Tropic.Good q7 true false q18) => @Iff.mp (q17 < 1) _ (Tropic.Op.ltNot q7 q17 q10) (Slot.ell_lt (Quote.s c)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q10 q17)
                                                 (@Tropic.Step.sign_cover q7 q18 q58))
                                               have q61 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q7 q21 9 q18 23 rfl rfl) (Classical.byContradiction q60)
                                               have q62 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q61 2
                                               have q63 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q57) _ q62
                                               have q64 := Tropic.spot_intro q7 q21 19 (Tropic.Op.sub q7 (Scale.v ⊥) 2) 23 rfl rfl
                                               have q65 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ _) Scale.v_bot)
                                               have q66 := Tropic.spot_intro q7 q21 21 (Tropic.Op.sub q7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 23 rfl rfl
                                               have q67 := Tropic.Op.eqSub q7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
                                               have q68 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q67 rfl
                                               have q69 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ q66 (Tropic.Step.of_zero _ _ true q68)
                                               have q73 := fun (q53 : ¬Tropic.Promo q7 true q17 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17)))
                                                 (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q52 q53) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 19))
                                                 (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q64 q65) _ q70 :); (Tropic.Lin.finish q7 q21 true q17 true (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q7 q21 10 q17 23 rfl rfl) (Tropic.Pack.plus
                                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 18)) 1)
                                                                                                          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                          (Nat.pow 23 11))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19))
                                                                                                          (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                          (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))))))
                                                                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.plus
                                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))))))
                                                                                                          (Tropic.Lin.plus _ _ _ _ _ q63 _ q71) 1 (@Tropic.checked q7 q21 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q16 q17) (HB.ell_pos
                                                 (Slot.I (Quote.s c)))) :)
                                               have q74 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q73)
                                               have q75 := Tropic.Mag.weak _ _ _ q8 _ _ q52 _ _ (Tropic.spot_intro q7 q21 11 q10 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q8 _ _ q74 q45)
                                                 (Tropic.Mag.twoMark q7 q19)
                                               have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q49 _ q48) _ (Tropic.Mag.plus _ _ _ _ q51 _ q75)
                                               have q77 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q21 10 q17 23 rfl rfl) _ _ q52 q74 q45 (Tropic.Mag.twoMark q7 q19)
                                               have q80 := @Iff.mp _ (¬Tropic.Cmp q7 q36 q9 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                               have q84 := fun (q79 : Tropic.Cmp q7 q8 q9 q17) => have q81 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 8 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q21 10 q17 23 rfl rfl) q79
                                                 (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.twoMark q7 q19) :); have q82 := (Tropic.Mag.plus _ _ _ _ q75 _ (Tropic.Mag.plus _ _ _ _ q77 _ q81) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                 (Tropic.spot_intro q7 q21 11 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q21 8 q9 23 rfl rfl) q35 q39 _ q82 (@Tropic.checked q7 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q83 :)
                                               have q85 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q21 10 q17 23 rfl rfl) q84
                                               have q86 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q21 _ q9 _ q27) (Tropic.Pack.spot (Nat.pow 23 10)) q85
                                               have q89 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 q18 _ (Tropic.spot_intro q7 q21 9 q18 23 rfl rfl) q17 _
                                                 (Tropic.spot_intro q7 q21 10 q17 23 rfl rfl) q10 _ (Tropic.spot_intro q7 q21 11 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q17)))
                                               have q91 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q7 q21 10 q17 23 rfl rfl) (Classical.byContradiction q32)
                                               have q95 := fun (q93 : Tropic.Good q7 true true q18) => @Iff.mp (q17 < 1) _ (Tropic.Op.ltNot q7 q17 q10) (Slot.ell_lt (Quote.s c)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q10 q17) q93)
                                               have q97 := fun (q88 : ¬Tropic.Cmp q7 q8 q18 q10) => have q90 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q21 11 q10 23 rfl rfl) q88 :);
                                                 have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q90 (Tropic.Pack.spot (Nat.pow 23 10)) q91 :);
                                                 (Tropic.Lin.finish q7 q21 true q18 true (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q7 q21 9 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 23 11))) (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q92) 0 (@Tropic.checked q7 q21 _ 23 rfl rfl) q95 :)
                                               have q101 := fun (q98 : Tropic.Good q7 false false q18) => have q99 := (@Iff.mpr _ (Tropic.Good q7 true true q18) (Tropic.Op.leSub q7 q10 q17) (Tropic.Step.of_zero _ _ true q98) :);
                                                 (@Iff.mp (q17 < 1) _ (Tropic.Op.ltNot q7 q17 q10) (Slot.ell_lt (Quote.s c)) q99 :)
                                               have q102 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 9 q18 23 rfl rfl) _ _ (Tropic.spot_intro q7 q21 11 q10 23 rfl rfl) (Classical.byContradiction q97) q101
                                                 (Tropic.Mag.twoMark q7 q19)
                                               have q105 := fun (q87 : Tropic.Cmp q7 q8 q9 q18) => have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 8 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q21 9 q18 23 rfl rfl) q87
                                                 (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.twoMark q7 q19) :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 11 q10 23 rfl rfl) _ _
                                                 (Tropic.spot_intro q7 q21 8 q9 23 rfl rfl) q35 q39 _ (Tropic.Mag.plus _ _ _ _ q102 _ q103) (@Tropic.checked q7 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q104 :)
                                               have q106 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q21 9 q18 23 rfl rfl) q105
                                               have q110 := fun (q78 : ¬Tropic.Cmp q7 q8 q9 q11) => have q107 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q21 12 q11 23 rfl rfl) q78 :);
                                                 have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q106 (Tropic.Pack.spot (Nat.pow 23 12)) q107 :);
                                                 (Tropic.Lin.finish q7 q21 false q9 false (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q7 q21 8 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.swap
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))) (Tropic.Pack.spot
                                                    (Nat.pow 23 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Lin.plus _ _ _ _ _ q86 _ q108) 0 (@Tropic.checked q7 q21 _ 23 rfl rfl)
                                                    (Tropic.Step.cmp_z _ _ _ _ q80) :)
                                               have q111 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 8 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q21 12 q11 23 rfl rfl) (Classical.byContradiction q110)
                                                 (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.twoMark q7 q19)
                                               have q115 := fun (q112 : Tropic.Good q7 false false q11) => have q113 := (@Iff.mpr _ (Tropic.Good q7 true true q11) (Tropic.Op.leSub q7 q9 q10) (Tropic.Step.of_zero _ _ true q112) :);
                                                 (@Iff.mp (1 < q9) _ (Tropic.Op.ltNot q7 q10 q9) (And.left (Params.gaps_floorWide q2)) q113 :)
                                               have q119 := Tropic.spot_intro q7 q21 13 (Tropic.Op.sub q7 q14 q19) 23 rfl rfl
                                               have q120 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q14 q19)) (Tropic.Op.leSub q7 q14 q19) (@And.right _ _ (@And.right _ _ hs))
                                               have q124 := fun (q117 : ¬Tropic.Promo q7 true q14 q19) => have q118 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q21 14 q19 23 rfl rfl) q117 :);
                                                 have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q118 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))
                                                 (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q119 q120) :); have q122 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q21 _ q14 _ (@Tropic.Lin.radd q7 q21 _ _
                                                 (@Tropic.spot_intro q7 q21 13 _ 23 rfl rfl) q19 _ (Tropic.spot_intro q7 q21 14 q19 23 rfl rfl) q14 _ (Tropic.spot_intro q7 q21 15 q14 23 rfl rfl) (@Tropic.Op.subRow q7 q14 q19))) _ q121 :);
                                                 (Tropic.Lin.finish q7 q21 true q14 true (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.spot_intro q7 q21 15 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) q122 0 (@Tropic.checked q7 q21 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q16 q14) (Slot.t_pos (Quote.s c))) :)
                                               have q125 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q124)
                                               have q126 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q21 15 q14 23 rfl rfl) _ _ (Tropic.spot_intro q7 q21 14 q19 23 rfl rfl) q125 q42 (Tropic.Mag.twoMark q7 q19)
                                               have q129 := fun (q34 : Tropic.Cmp q7 q8 q11 (q14 * Slot.ell (Quote.s c))) => have q116 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 12 q11 23 rfl rfl) _ _ q23 q34 q115
                                                 (Tropic.Mag.twoMark q7 q19) :); have q127 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q77 _ q111) _ (Tropic.Mag.plus _ _ _ _ q116 _ q126) :);
                                                 have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 11 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q21 8 q9 23 rfl rfl) q35 q39 _ (Tropic.Mag.plus _ _ _ _ q76 _ q127)
                                                 (@Tropic.checked q7 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q128 :)
                                               have q130 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q23 q129)
                                               have q133 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 0 _ 23 rfl rfl) q16 _
                                                 (@Tropic.spot_intro q7 q21 1 q16 23 rfl rfl) q13 _ (Tropic.spot_intro q7 q21 2 q13 23 rfl rfl) (@Tropic.Op.subRow q7 q13 q16)))
                                               have q134 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q16)
                                               have q135 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q7 q21 1 q16 23 rfl rfl) q134
                                               have q136 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q7 q21 0 _ 23 rfl rfl) (Tropic.Op.maxY q7 q12 q16)
                                               have q137 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 1)) q135 (Tropic.Pack.spot (Nat.pow 23 0)) q136
                                               have q139 := fun (q132 : ¬Tropic.Good q7 true false q13) => Tropic.Lin.finish q7 q21 true q13 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q21 2 q13 23 rfl rfl)
                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q133 _ q137) 0 (@Tropic.checked q7 q21 _ 23 rfl rfl) q132
                                               have q141 := fun (q131 : Tropic.Promo q7 false q11 q13) => Tropic.Step.promo_sign _ _ _ _ q131 (Classical.byContradiction q139)
                                               have q142 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q21 2 q13 23 rfl rfl) q141
                                               have q145 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q21 9 q18 23 rfl rfl) (Classical.byContradiction q60)
                                               have q146 := Tropic.spot_intro q7 q21 7 (Tropic.Op.sub q7 q9 (Quote.y c)) 23 rfl rfl
                                               have q147 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q9 (Quote.y c))) (Tropic.Op.leSub q7 q9 (Quote.y c)) (@And.right _ _ hy)
                                               have q148 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q146 q147) (Tropic.Pack.spot (Nat.pow 23 9)) q145
                                               have q152 := fun (q150 : Tropic.Good q7 true true q11) => @Iff.mp (1 < q9) _ (Tropic.Op.ltNot q7 q10 q9) (And.left (Params.gaps_floorWide q2)) (@Iff.mpr _ _ (Tropic.Op.leSub q7 q9 q10) q150)
                                               have q154 := fun (q5 : ¬Tropic.Cmp q7 q8 q11 (Tropic.Op.sub q7 q13 q12)) => have q143 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q7 q21 6 _ 23 rfl rfl) q5 :);
                                                 have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) q142 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q143 :); have q149 := (Tropic.Lin.plus _ _ _ _ _
                                                 (Tropic.Lin.plus _ _ _ _ _ q29 _ q130) _ (Tropic.Lin.plus _ _ _ _ _ q144 _ q148) :);
                                                 (Tropic.Lin.finish q7 q21 true q11 true (Tropic.Pack.spot (Nat.pow 23 12)) (@Tropic.spot_intro q7 _ 12 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))))
                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))))))
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.spot (Nat.pow 23 9))))) q149 0
                                                    (@Tropic.checked q7 q21 _ 23 rfl rfl) q152 :)
                                               have q155 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q154) q115
                                               have q156 := Tropic.Step.of_zero _ (Tropic.Op.sub q7 q13 q16) true (Tropic.Op.maxComp q7 q12 q16 q155)
                                               have q157 := Tropic.spot_intro q7 q21 0 (Tropic.Op.sub q7 q13 q16) 23 rfl rfl
                                               have q158 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q16)
                                               have q159 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q7 q21 1 q16 23 rfl rfl) q158
                                               have q160 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q159 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q157 q156)
                                               have q161 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.radd q7 q21 _ _ q157 q16 _ (Tropic.spot_intro q7 q21 1 q16 23 rfl rfl) q13 _ (Tropic.spot_intro q7 q21 2 q13 23 rfl rfl)
                                                 (@Tropic.Op.subRow q7 q13 q16))
                                               have q169 := fun (q1 : ¬AlmostLE q4 (Slot.mu (Quote.s c)) (Quote.y c)) => have q164 := (fun (q163 : ¬Tropic.Cmp q7 q4 q10 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q163) :); have q167 := (fun
                                                 (q162 : Tropic.Good q7 true true q13) => have q165 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q139) q162 :); (Tropic.Step.cmp_link _ _ _ _
                                                 (Classical.byContradiction q164) q39 q165 :) :); (Tropic.Lin.finish q7 q21 true q13 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro _ _ 2 _ 23 rfl rfl) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                                                                     (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                                                                     (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Lin.plus _ _ _ _ _ q161 _ q160) 0 (@Tropic.checked q7 q21 _ 23 rfl rfl) q167 :)
                                               exact Classical.byContradiction q169)) x
  rw [← z.emitCart_last c f]
  exact ⟨_, (Hom.comp_apply ..).symm⟩

end Plates

namespace Span
variable {z : Plates true} [z.G.Small Quota] [Rooted z] (b : Span z)

theorem guard_cart {c : Quote} (hs : z.Live c.s) (hy : z.Wide c.y) (f : z.Cart) :
    z.height (b.guard c.s c.y).zone ≤ z.costCart c f b.L - z.costCart c f b.U := by
  have s := z.segment_rule (Spell.ofDesc (Descends.inr ..)) (z.emitCart_last c f)
    (z.restrict_mono b.le _) (b.syncU.ev_eq hs hy.width (by (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 := z.toParams
                                                             let q3 := q2.toSettings
                                                             let q4 := Scale.v q3.sharp
                                                             have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                             let q8 := Tropic.Step.two q7
                                                             let q9 := Params.floorWide q2
                                                             let q10 := Tropic.Step.one q7
                                                             let q11 := Tropic.Op.sub q7 q9 q10
                                                             let q12 := Slot.mu (Quote.s c) - Quote.y c
                                                             let q13 := max q12 0
                                                             let q14 := Slot.t (Quote.s c)
                                                             have q15 := Tropic.Op.subRow q7 (q14 * Slot.ell (Quote.s c)) (Quote.y c)
                                                             let q16 := Tropic.Step.zero q7
                                                             let q17 := HB.ell (Slot.I (Quote.s c))
                                                             let q18 := Tropic.Op.sub q7 q10 q17
                                                             let q19 := Params.slotCap q2
                                                             have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                             let q21 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Op.sub q7 q13 q16) fun h => q16)
                                                                                                (Tropic.fork q7 2 (fun h => q13) (Tropic.fork q7 3 (fun h => q12) fun h => Quote.y c))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h =>
                                                                                                q14 * Slot.ell (Quote.s c)) (Tropic.fork q7 6 (fun h => Tropic.Op.sub q7 q13 q12) fun h => Tropic.Op.sub q7 q9 (Quote.y c))) (Tropic.fork q7 8
                                                                                                (fun h => q9) (Tropic.fork q7 9 (fun h => q18) fun h => q17)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q10) fun h =>
                                                               q11) (Tropic.fork q7 13 (fun h => Tropic.Op.sub q7 q14 q19) (Tropic.fork q7 14 (fun h => q19) fun h => q14))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h =>
                                                               Tropic.Step.cost q7 q19) (Tropic.fork q7 17 (fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1)) fun h => 2)) (Tropic.fork q7 19 (fun h => Tropic.Op.sub q7 (Scale.v ⊥) 2)
                                                               (Tropic.fork q7 20 (fun h => Scale.v ⊥) fun h => Tropic.Op.sub q7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))))) }
                                                             have q22 := Tropic.spot_intro q7 q21 4 (Quote.y c) 23 rfl rfl
                                                             have q23 := Tropic.spot_intro q7 q21 5 (q14 * Slot.ell (Quote.s c)) 23 rfl rfl
                                                             have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q21 3 q12 23 rfl rfl) _ _ q22 _ _ q23 q15
                                                             have q25 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q21 6 _ 23 rfl rfl) _ _ (Tropic.spot_intro q7 q21 3 q12 23 rfl rfl) _ _ (Tropic.spot_intro q7 q21 2 q13 23 rfl rfl)
                                                               (Tropic.Op.subRow q7 q13 q12)
                                                             have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q24) _ q25
                                                             have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 q18 _ (@Tropic.spot_intro q7 q21 9 q18 23 rfl rfl) q17 _
                                                               (@Tropic.spot_intro q7 q21 10 q17 23 rfl rfl) q10 _ (@Tropic.spot_intro q7 q21 11 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q17))) _ (@Tropic.Lin.rzNeg q7 q21 _
                                                               (@Tropic.Lin.radd q7 q21 q11 _ (@Tropic.spot_intro q7 q21 12 q11 23 rfl rfl) q10 _ (@Tropic.spot_intro q7 q21 11 q10 23 rfl rfl) q9 _ (@Tropic.spot_intro q7 q21 8 q9 23 rfl rfl)
                                                               (@Tropic.Op.subRow q7 q9 q10)))
                                                             have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 7 _ 23 rfl rfl) _ _ q22 q9 _ (@Tropic.spot_intro q7 q21 8 q9 23 rfl rfl)
                                                               (@Tropic.Op.subRow q7 q9 _)) _ q27
                                                             have q29 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q28)
                                                             have q32 := fun (q30 : ¬Tropic.Good q7 true false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q7 true true q17) (Tropic.Op.ltNot q7 q16 q17) (HB.ell_pos (Slot.I (Quote.s c)))
                                                               (Tropic.Step.sign_cover _ _ q30)
                                                             have q33 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q21 10 q17 23 rfl rfl) (Classical.byContradiction q32)
                                                             have q35 := @Iff.mp _ (¬Tropic.Cmp q7 q19 q9 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                             let q36 := Scale.v q3.u
                                                             let q37 := q3.bar
                                                             have q38 := @Iff.mp _ (¬Tropic.Cmp q7 q36 q37 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                             have q39 := Tropic.Step.cmp_link q7 (Scale.v q3.r) q37 q10 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q38)
                                                             have q42 := fun (q40 : Tropic.Good q7 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q7 true true q14) (Tropic.Op.ltNot q7 q16 q14) (Slot.t_pos (Quote.s c))
                                                               (Tropic.Step.of_zero q7 q14 true q40)
                                                             have q45 := fun (q43 : Tropic.Good q7 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q7 true true q17) (Tropic.Op.ltNot q7 q16 q17) (HB.ell_pos (Slot.I (Quote.s c)))
                                                               (Tropic.Step.of_zero q7 q17 true q43)
                                                             have q46 := Tropic.Step.prod_nz q7 q14 q17 (q14 * Slot.ell (Quote.s c)) rfl q42 q45
                                                             have q47 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q21 15 q14 23 rfl rfl) _ _ (Tropic.spot_intro q7 q21 10 q17 23 rfl rfl) _ _ q23 rfl q46
                                                             have q48 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q21 16 _ 23 rfl rfl) (Tropic.Mag.rootMark q7 q19)
                                                             have q49 := Tropic.Mag.ofUnit _ _ q19 _ q47
                                                             have q50 := @Iff.mp _ (¬Tropic.Cmp q7 q36 q19 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                             have q51 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q21 14 q19 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 16 _ 23 rfl rfl) (Tropic.Step.cost_lb q7 q19)
                                                               (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q7 q19)
                                                             have q52 := Tropic.spot_intro q7 q21 17 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 23 rfl rfl
                                                             have q54 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q21 18 2 23 rfl rfl) _ _ (Tropic.spot_intro q7 q21 11 q10 23 rfl rfl) _ _ (Tropic.Op.castRow q7 2)
                                                             have q55 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 q18 _ (@Tropic.spot_intro q7 q21 9 q18 23 rfl rfl) q17 _
                                                               (Tropic.spot_intro q7 q21 10 q17 23 rfl rfl) q10 _ (Tropic.spot_intro q7 q21 11 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q17))) 2
                                                             have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 19 _ 23 rfl rfl) _ _
                                                               (Tropic.spot_intro q7 q21 18 2 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 20 _ 23 rfl rfl) (@Tropic.Op.subRow q7 _ _))) _ (@Tropic.Lin.radd q7 q21 _ _
                                                               (@Tropic.spot_intro q7 q21 21 _ 23 rfl rfl) _ _ q52 _ _ (@Tropic.spot_intro q7 q21 20 _ 23 rfl rfl) (@Tropic.Op.subRow q7 _ _))
                                                             have q57 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q54 _ q55) _ q56
                                                             have q60 := fun (q58 : ¬Tropic.Good q7 true false q18) => @Iff.mp (q17 < 1) _ (Tropic.Op.ltNot q7 q17 q10) (Slot.ell_lt (Quote.s c)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q10 q17)
                                                               (@Tropic.Step.sign_cover q7 q18 q58))
                                                             have q61 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q7 q21 9 q18 23 rfl rfl) (Classical.byContradiction q60)
                                                             have q62 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q61 2
                                                             have q63 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q57) _ q62
                                                             have q64 := Tropic.spot_intro q7 q21 19 (Tropic.Op.sub q7 (Scale.v ⊥) 2) 23 rfl rfl
                                                             have q65 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ _) Scale.v_bot)
                                                             have q66 := Tropic.spot_intro q7 q21 21 (Tropic.Op.sub q7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 23 rfl rfl
                                                             have q67 := Tropic.Op.eqSub q7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
                                                             have q68 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q67 rfl
                                                             have q69 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ q66 (Tropic.Step.of_zero _ _ true q68)
                                                             have q73 := fun (q53 : ¬Tropic.Promo q7 true q17 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 23 17))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q52 q53) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _
                                                               (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q64 q65) _ q70 :);
                                                               (Tropic.Lin.finish q7 q21 true q17 true (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q7 q21 10 q17 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 2)))
                                                                  (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 23 11))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.spot
                                                                  (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.Pack.spot
                                                                  (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 23 19)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))))))
                                                                  (Tropic.Lin.plus _ _ _ _ _ q63 _ q71) 1 (@Tropic.checked q7 q21 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q16 q17) (HB.ell_pos (Slot.I (Quote.s c)))) :)
                                                             have q74 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q73)
                                                             have q75 := Tropic.Mag.weak _ _ _ q8 _ _ q52 _ _ (Tropic.spot_intro q7 q21 11 q10 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1))
                                                               (Tropic.Step.cmp_link _ q8 _ _ q74 q45) (Tropic.Mag.twoMark q7 q19)
                                                             have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q49 _ q48) _ (Tropic.Mag.plus _ _ _ _ q51 _ q75)
                                                             have q77 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q21 10 q17 23 rfl rfl) _ _ q52 q74 q45 (Tropic.Mag.twoMark q7 q19)
                                                             have q80 := @Iff.mp _ (¬Tropic.Cmp q7 q36 q9 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                             have q84 := fun (q79 : Tropic.Cmp q7 q8 q9 q17) => have q81 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 8 q9 23 rfl rfl) _ _
                                                               (Tropic.spot_intro q7 q21 10 q17 23 rfl rfl) q79 (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.twoMark q7 q19) :); have q82 := (Tropic.Mag.plus _ _ _ _ q75 _
                                                               (Tropic.Mag.plus _ _ _ _ q77 _ q81) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 11 q10 23 rfl rfl) _ _
                                                               (Tropic.spot_intro q7 q21 8 q9 23 rfl rfl) q35 q39 _ q82 (@Tropic.checked q7 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q83 :)
                                                             have q85 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q21 10 q17 23 rfl rfl) q84
                                                             have q86 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q21 _ q9 _ q27) (Tropic.Pack.spot (Nat.pow 23 10)) q85
                                                             have q89 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 q18 _ (Tropic.spot_intro q7 q21 9 q18 23 rfl rfl) q17 _
                                                               (Tropic.spot_intro q7 q21 10 q17 23 rfl rfl) q10 _ (Tropic.spot_intro q7 q21 11 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q17)))
                                                             have q91 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q7 q21 10 q17 23 rfl rfl) (Classical.byContradiction q32)
                                                             have q95 := fun (q93 : Tropic.Good q7 true true q18) => @Iff.mp (q17 < 1) _ (Tropic.Op.ltNot q7 q17 q10) (Slot.ell_lt (Quote.s c)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q10 q17) q93)
                                                             have q97 := fun (q88 : ¬Tropic.Cmp q7 q8 q18 q10) => have q90 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q21 11 q10 23 rfl rfl) q88 :);
                                                               have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q90 (Tropic.Pack.spot (Nat.pow 23 10)) q91 :);
                                                               (Tropic.Lin.finish q7 q21 true q18 true (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q7 q21 9 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q92) 0
                                                                  (@Tropic.checked q7 q21 _ 23 rfl rfl) q95 :)
                                                             have q101 := fun (q98 : Tropic.Good q7 false false q18) => have q99 := (@Iff.mpr _ (Tropic.Good q7 true true q18) (Tropic.Op.leSub q7 q10 q17)
                                                               (Tropic.Step.of_zero _ _ true q98) :); (@Iff.mp (q17 < 1) _ (Tropic.Op.ltNot q7 q17 q10) (Slot.ell_lt (Quote.s c)) q99 :)
                                                             have q102 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 9 q18 23 rfl rfl) _ _ (Tropic.spot_intro q7 q21 11 q10 23 rfl rfl) (Classical.byContradiction q97) q101
                                                               (Tropic.Mag.twoMark q7 q19)
                                                             have q105 := fun (q87 : Tropic.Cmp q7 q8 q9 q18) => have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 8 q9 23 rfl rfl) _ _
                                                               (Tropic.spot_intro q7 q21 9 q18 23 rfl rfl) q87 (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.twoMark q7 q19) :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                               (Tropic.spot_intro q7 q21 11 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q21 8 q9 23 rfl rfl) q35 q39 _ (Tropic.Mag.plus _ _ _ _ q102 _ q103)
                                                               (@Tropic.checked q7 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q104 :)
                                                             have q106 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q21 9 q18 23 rfl rfl) q105
                                                             have q110 := fun (q78 : ¬Tropic.Cmp q7 q8 q9 q11) => have q107 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q21 12 q11 23 rfl rfl) q78 :);
                                                               have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q106 (Tropic.Pack.spot (Nat.pow 23 12)) q107 :);
                                                               (Tropic.Lin.finish q7 q21 false q9 false (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q7 q21 8 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 23 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 23 8)))))) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 12))))
                                                                  (Tropic.Lin.plus _ _ _ _ _ q86 _ q108) 0 (@Tropic.checked q7 q21 _ 23 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q80) :)
                                                             have q111 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 8 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q21 12 q11 23 rfl rfl) (Classical.byContradiction q110)
                                                               (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.twoMark q7 q19)
                                                             have q115 := fun (q112 : Tropic.Good q7 false false q11) => have q113 := (@Iff.mpr _ (Tropic.Good q7 true true q11) (Tropic.Op.leSub q7 q9 q10)
                                                               (Tropic.Step.of_zero _ _ true q112) :); (@Iff.mp (1 < q9) _ (Tropic.Op.ltNot q7 q10 q9) (And.left (Params.gaps_floorWide q2)) q113 :)
                                                             have q119 := Tropic.spot_intro q7 q21 13 (Tropic.Op.sub q7 q14 q19) 23 rfl rfl
                                                             have q120 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q14 q19)) (Tropic.Op.leSub q7 q14 q19) (@And.right _ _ (@And.right _ _ hs))
                                                             have q124 := fun (q117 : ¬Tropic.Promo q7 true q14 q19) => have q118 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q21 14 q19 23 rfl rfl) q117 :);
                                                               have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q118 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))
                                                               (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q119 q120) :); have q122 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q21 _ q14 _ (@Tropic.Lin.radd q7 q21 _ _
                                                               (@Tropic.spot_intro q7 q21 13 _ 23 rfl rfl) q19 _ (Tropic.spot_intro q7 q21 14 q19 23 rfl rfl) q14 _ (Tropic.spot_intro q7 q21 15 q14 23 rfl rfl)
                                                               (@Tropic.Op.subRow q7 q14 q19))) _ q121 :); (Tropic.Lin.finish q7 q21 true q14 true (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.spot_intro q7 q21 15 q14 23 rfl rfl)
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 14)))
                                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14)))
                                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) q122 0 (@Tropic.checked q7 q21 _ 23 rfl rfl) (@Iff.mp _ _
                                                               (Tropic.Op.ltNot q7 q16 q14) (Slot.t_pos (Quote.s c))) :)
                                                             have q125 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q124)
                                                             have q126 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q21 15 q14 23 rfl rfl) _ _ (Tropic.spot_intro q7 q21 14 q19 23 rfl rfl) q125 q42 (Tropic.Mag.twoMark q7 q19)
                                                             have q129 := fun (q34 : Tropic.Cmp q7 q8 q11 (q14 * Slot.ell (Quote.s c))) => have q116 := (Tropic.Mag.weak _ _ _ _ _ _
                                                               (Tropic.spot_intro q7 q21 12 q11 23 rfl rfl) _ _ q23 q34 q115 (Tropic.Mag.twoMark q7 q19) :); have q127 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q77 _ q111) _
                                                               (Tropic.Mag.plus _ _ _ _ q116 _ q126) :); have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 11 q10 23 rfl rfl) _ _
                                                               (Tropic.spot_intro q7 q21 8 q9 23 rfl rfl) q35 q39 _ (Tropic.Mag.plus _ _ _ _ q76 _ q127) (@Tropic.checked q7 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q128 :)
                                                             have q130 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q23 q129)
                                                             have q133 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 0 _ 23 rfl rfl) q16 _
                                                               (@Tropic.spot_intro q7 q21 1 q16 23 rfl rfl) q13 _ (Tropic.spot_intro q7 q21 2 q13 23 rfl rfl) (@Tropic.Op.subRow q7 q13 q16)))
                                                             have q134 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q16)
                                                             have q135 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q7 q21 1 q16 23 rfl rfl) q134
                                                             have q136 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q7 q21 0 _ 23 rfl rfl) (Tropic.Op.maxY q7 q12 q16)
                                                             have q137 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 1)) q135 (Tropic.Pack.spot (Nat.pow 23 0)) q136
                                                             have q139 := fun (q132 : ¬Tropic.Good q7 true false q13) => Tropic.Lin.finish q7 q21 true q13 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q21 2 q13 23 rfl rfl)
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q133 _ q137) 0
                                                               (@Tropic.checked q7 q21 _ 23 rfl rfl) q132
                                                             have q141 := fun (q131 : Tropic.Promo q7 false q11 q13) => Tropic.Step.promo_sign _ _ _ _ q131 (Classical.byContradiction q139)
                                                             have q142 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q21 2 q13 23 rfl rfl) q141
                                                             have q145 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q21 9 q18 23 rfl rfl) (Classical.byContradiction q60)
                                                             have q146 := Tropic.spot_intro q7 q21 7 (Tropic.Op.sub q7 q9 (Quote.y c)) 23 rfl rfl
                                                             have q147 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q9 (Quote.y c))) (Tropic.Op.leSub q7 q9 (Quote.y c)) (@And.right _ _ hy)
                                                             have q148 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q146 q147) (Tropic.Pack.spot (Nat.pow 23 9)) q145
                                                             have q152 := fun (q150 : Tropic.Good q7 true true q11) => @Iff.mp (1 < q9) _ (Tropic.Op.ltNot q7 q10 q9) (And.left (Params.gaps_floorWide q2)) (@Iff.mpr _ _
                                                               (Tropic.Op.leSub q7 q9 q10) q150)
                                                             have q154 := fun (q5 : ¬Tropic.Cmp q7 q8 q11 (Tropic.Op.sub q7 q13 q12)) => have q143 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q7 q21 6 _ 23 rfl rfl) q5 :);
                                                               have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) q142 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q143 :);
                                                               have q149 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q29 _ q130) _ (Tropic.Lin.plus _ _ _ _ _ q144 _ q148) :);
                                                               (Tropic.Lin.finish q7 q21 true q11 true (Tropic.Pack.spot (Nat.pow 23 12)) (@Tropic.spot_intro q7 _ 12 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 4)))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9))
                                                                  (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.spot (Nat.pow 23 9))))) q149 0
                                                                  (@Tropic.checked q7 q21 _ 23 rfl rfl) q152 :)
                                                             have q155 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q154) q115
                                                             have q156 := Tropic.Step.of_zero _ (Tropic.Op.sub q7 q13 q16) true (Tropic.Op.maxComp q7 q12 q16 q155)
                                                             have q157 := Tropic.spot_intro q7 q21 0 (Tropic.Op.sub q7 q13 q16) 23 rfl rfl
                                                             have q158 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q16)
                                                             have q159 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q7 q21 1 q16 23 rfl rfl) q158
                                                             have q160 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q159 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))
                                                               (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q157 q156)
                                                             have q161 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.radd q7 q21 _ _ q157 q16 _ (Tropic.spot_intro q7 q21 1 q16 23 rfl rfl) q13 _ (Tropic.spot_intro q7 q21 2 q13 23 rfl rfl)
                                                               (@Tropic.Op.subRow q7 q13 q16))
                                                             have q169 := fun (q1 : ¬AlmostLE q4 (Slot.mu (Quote.s c)) (Quote.y c)) => have q164 := (fun (q163 : ¬Tropic.Cmp q7 q4 q10 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q163) :);
                                                               have q167 := (fun (q162 : Tropic.Good q7 true true q13) => have q165 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q139) q162 :); (Tropic.Step.cmp_link _ _ _ _
                                                               (Classical.byContradiction q164) q39 q165 :) :); (Tropic.Lin.finish q7 q21 true q13 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro _ _ 2 _ 23 rfl rfl)
                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1)))
                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))
                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Lin.plus _ _ _ _ _ q161 _ q160) 0
                                                                                                                   (@Tropic.checked q7 q21 _ 23 rfl rfl) q167 :)
                                                             exact Classical.byContradiction q169)))
  rw [b.syncU.flat_restrict,sub_zero] at s
  exact s

end Span

end OAI.NumberTheory.RankCircuits.Square
