-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Joint
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Inlet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX

lemma paired_range {G : Scale} {σ : Sig G} {C : HX G σ} {X Y Z U : C.Obj}
    {f : X ⟶ₕ Y} {g : X ⟶ₕ Z} {a : Y ⟶ₕ U} {b : Z ⟶ₕ U}
    (h : a.comp f = b.comp g) (onto : f.Surjective) (fill : b.ker ≤ g.image f.ker) :
    (f.pair g).range = (a.copair (-b)).ker := by
  ext v
  rw [Hom.mem_range,Hom.mem_ker,Hom.copair_apply,Hom.neg_apply,← sub_eq_add_neg,sub_eq_zero]
  constructor
  · rintro ⟨x,rfl⟩
    rw [Hom.pair_apply,HX.Obj.El.fst_pair,HX.Obj.El.snd_pair,
      ← Hom.comp_apply,h,Hom.comp_apply]
  · intro l
    obtain ⟨x,e⟩ := onto v.fst
    have k : v.snd - g x ∈ₕ b.ker := by
      rw [Hom.mem_ker,Hom.apply_sub,sub_eq_zero,← l,← e,← Hom.comp_apply,h,Hom.comp_apply]
    obtain ⟨y,p,q⟩ := Hom.mem_image.mp (fill k)
    exact ⟨y+x, by rw [Hom.pair_apply,Hom.apply_add,Hom.apply_add,q,sub_add_cancel,
      Hom.mem_ker.mp p,e,zero_add]; simp⟩

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] {z : Boat} [Fair z] {p : HPrime}
variable {s t : Slot} {k : ℕˢ} {x : ℝˢ}

namespace Hinge
variable (h : z.Hinge s t p k) (hx : z.Width x)
include h hx

lemma canPair :
    CanDraw (z.stageY p x) (z.deckPair s t p) (z.tailstock (p := p)) z.stock
      (z.keelLens s t) (z.rimLens s t) 1 := by
  have m := h.model_deckPair
  refine ⟨z.master_fitsY h.has hx.strip,m,Rod.sends_one.mpr ?_,Rod.sends_one.mpr ?_⟩
  · exact sup_le m.low (by rw [stroke_two_four]; exact Wind.mono _ (z.earth_joint ..))
  · exact sup_le m.high (Wind.mono _ (z.earth_joint ..))

lemma toPort : h.canPort.draw.comp (h.canPair hx).draw = z.launch s p x :=
  (h.canPort.plot.comp (h.canPair hx).plot).eq (z.plot_launch h.has h.low hx.strip) (one_mul _)

lemma toStar : h.canStar.draw.comp (h.canPair hx).draw = z.launch t p x :=
  (h.canStar.plot.comp (h.canPair hx).plot).eq (z.plot_launch h.has h.high hx.strip) (one_mul _)

lemma sights_launch :
    (z.sightLo s t p).comp (z.launch s p x) = (z.sightHi s t p).comp (z.launch t p x) := by
  rw [← h.toPort hx,← h.toStar hx,← Hom.comp_assoc,h.fiberComm,Hom.comp_assoc]

lemma fullJoint (l : (s.t+t.t)*p.log ≤ₐ[z.G.v] x) :
    ((h.canPair hx).draw.comp (z.lunar p x s.a s.b)).Surjective := by
  have hs := h.low; have ht := h.high; have hp := h.has
  exact z.floodArc hx h.model_deckPair (h.canPair hx).paints (z.earth_joint ..)
    (h.split.joint_roof _) (fun c off => h.off_joint ((h.fit.lit c).not.mp off) _)
    (fun _ _ hy m _ => h.joint_extra hy m (by (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1 _ qi2 _ qi3
                                               let q2 := z.toParams
                                               let q3 := q2.toSettings
                                               let q4 := q3.G
                                               let q5 := Slot.t s + Slot.t t
                                               let q6 := q5 * HPrime.log p
                                               let q7 := Scale.res q4 q6
                                               let q8 := Scale.res q4 qi2
                                               have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                                               let q12 := Scale.v q4
                                               let q13 := Tropic.Step.one q11
                                               let q15 := Scale.R.val q7
                                               let q16 := q6 - q15
                                               let q18 := Scale.R.val (Scale.res q4 x)
                                               let q19 := Scale.R.val q8
                                               let q20 := Tropic.Op.sub q11 q18 q19
                                               let q21 := slotCap q2
                                               have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               let q23 := Tropic.Op.sub q11 (HB.b (Slot.I s)) (2 * Slot.a s)
                                               let q24 := floorWide q2
                                               let q25 := q3.bar
                                               let q26 := Tropic.Op.sub q11 q15 q19
                                               let q27 := x - q18
                                               let q28 := Tropic.Op.sub q11 q19 q18
                                               let q29 := Tropic.Op.inv q11 2
                                               let q30 := Tropic.Op.sub q11 (HB.b (Slot.I s)) q21
                                               let q31 := Tropic.Op.sub q11 (Slot.t s) q21
                                               let q32 := Tropic.Op.sub q11 (Slot.t t) q21
                                               let q33 := HB.a (Slot.I s)
                                               let q34 : (Tropic.Basis q11) := { base := 39, env := Tropic.fork q11 19 (Tropic.fork q11 9 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q13) fun h => q6)
                                                                                   (Tropic.fork q11 2 (fun h => q5) (Tropic.fork q11 3 (fun h => HPrime.log p) fun h => Tropic.Step.cost q11 q21))) (Tropic.fork q11 6 (Tropic.fork q11 5
                                                                                   (fun h => q21) fun h => q23) (Tropic.fork q11 7 (fun h => q24) (Tropic.fork q11 8 (fun h => Tropic.Step.cost q11 q24) fun h => Scale.v (d q2)))))
                                                                                   (Tropic.fork q11 14 (Tropic.fork q11 11 (Tropic.fork q11 10 (fun h => Tropic.Step.cost q11 (Scale.v (d q2))) fun h => q25) (Tropic.fork q11 12 (fun h =>
                                                                                   Scale.v q3.h) (Tropic.fork q11 13 (fun h => Tropic.Step.cost q11 (Scale.v q3.h)) fun h => q12))) (Tropic.fork q11 16 (Tropic.fork q11 15 (fun h =>
                                                                                   Tropic.Step.cost q11 q12) fun h => q16) (Tropic.fork q11 17 (fun h => q20) (Tropic.fork q11 18 (fun h => q26) fun h => q19))))) (Tropic.fork q11 29
                                                 (Tropic.fork q11 24 (Tropic.fork q11 21 (Tropic.fork q11 20 (fun h => q15) fun h => q6 - x) (Tropic.fork q11 22 (fun h => x) (Tropic.fork q11 23 (fun h => Tropic.Op.sub q11 (max (q6 - x) 0)
                                                 (q6 - x)) fun h => max (q6 - x) 0))) (Tropic.fork q11 26 (Tropic.fork q11 25 (fun h => q18) fun h => q27) (Tropic.fork q11 27 (fun h => Tropic.Op.sub q11 q19 q15) (Tropic.fork q11 28
                                                 (fun h => q28) fun h => 1 / 2)))) (Tropic.fork q11 34 (Tropic.fork q11 31 (Tropic.fork q11 30 (fun h => q29) fun h => Tropic.Op.sub q11 (1 / 2) (HPrime.log p)) (Tropic.fork q11 32 (fun h =>
                                                 Slot.t s) (Tropic.fork q11 33 (fun h => Slot.t t) fun h => q30))) (Tropic.fork q11 37 (Tropic.fork q11 35 (fun h => HB.b (Slot.I s)) (Tropic.fork q11 36 (fun h => q31) fun h => q32))
                                                 (Tropic.fork q11 38 (fun h => 2 * Slot.a s) (Tropic.fork q11 39 (fun h => q33) fun h => Tropic.Op.sub q11 (HB.b (Slot.I s)) q33))))) }
                                               have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q34 21 (q6 - x) 39 rfl rfl) _ _ (Tropic.spot_intro q11 q34 22 x 39 rfl rfl) _ _ (Tropic.spot_intro q11 q34 1 q6 39 rfl rfl)
                                                 (Tropic.Op.subRow q11 q6 x)
                                               have q36 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q11 q34 _ _ (@Tropic.spot_intro q11 q34 23 _ 39 rfl rfl) _ _ (Tropic.spot_intro q11 q34 21 (q6 - x) 39 rfl rfl) _ _
                                                 (@Tropic.spot_intro q11 q34 24 _ 39 rfl rfl) (@Tropic.Op.subRow q11 _ _))
                                               have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 _ _ (@Tropic.Lin.radd q11 _ _ _ (@Tropic.spot_intro q11 _ 18 _ 39 rfl rfl) q19 _ (@Tropic.spot_intro q11 _ 19 q19 39 rfl rfl) q15 _
                                                 (@Tropic.spot_intro q11 _ 20 q15 39 rfl rfl) (@Tropic.Op.subRow q11 q15 q19))) _ (Tropic.Lin.rzPlus _ _ _ q35 _ q36)
                                               have q38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q34 17 q20 39 rfl rfl) _ _ (Tropic.spot_intro q11 q34 19 q19 39 rfl rfl) _ _ (Tropic.spot_intro q11 q34 25 q18 39 rfl rfl)
                                                 (Tropic.Op.subRow q11 q18 q19)
                                               have q39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q34 26 q27 39 rfl rfl) _ _ (Tropic.spot_intro q11 q34 25 q18 39 rfl rfl) _ _ (Tropic.spot_intro q11 q34 22 x 39 rfl rfl)
                                                 (Tropic.Op.subRow q11 x q18)
                                               have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q34 _ (@Tropic.Lin.radd q11 q34 q16 _ (@Tropic.spot_intro q11 q34 16 q16 39 rfl rfl) q15 _
                                                 (@Tropic.spot_intro q11 q34 20 q15 39 rfl rfl) q6 _ (Tropic.spot_intro q11 q34 1 q6 39 rfl rfl) (@Tropic.Op.subRow q11 q6 q15))) _ q39
                                               have q41 := Tropic.Lin.rzPlus _ _ _ q37 _ (Tropic.Lin.rzPlus _ _ _ q38 _ q40)
                                               have q43 := Tropic.Lin.ofZero _ _ true q26 _ (@Tropic.Lin.rzPlus q11 q34 _ (@Tropic.Lin.radd q11 q34 _ _ (@Tropic.spot_intro q11 q34 27 _ 39 rfl rfl) q15 _
                                                 (@Tropic.spot_intro q11 q34 20 q15 39 rfl rfl) q19 _ (Tropic.spot_intro q11 q34 19 q19 39 rfl rfl) (@Tropic.Op.subRow q11 q19 q15)) _ (@Tropic.Lin.radd q11 q34 q26 _
                                                 (Tropic.spot_intro q11 q34 18 q26 39 rfl rfl) q19 _ (Tropic.spot_intro q11 q34 19 q19 39 rfl rfl) q15 _ (@Tropic.spot_intro q11 q34 20 q15 39 rfl rfl) (@Tropic.Op.subRow q11 q15 q19)))
                                               let q54 := Tropic.Step.two q11
                                               have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q34 _ (@Tropic.Lin.radd q11 q34 q28 _ (Tropic.spot_intro q11 q34 28 q28 39 rfl rfl) q18 _
                                                 (Tropic.spot_intro q11 q34 25 q18 39 rfl rfl) q19 _ (Tropic.spot_intro q11 q34 19 q19 39 rfl rfl) (@Tropic.Op.subRow q11 q19 q18))) _ (@Tropic.Lin.rzNeg q11 q34 _ q38)
                                               have q61 := fun (q59 : Tropic.Good q11 true true q28) => Iff.mp (Tropic.Op.ltNot q11 q18 q19) (@Iff.mp _ _ (@RTrop.lt q4 _ q8) qi3) (@Iff.mpr _ _ (@Tropic.Op.leSub q11 q19 q18) q59)
                                               have q63 := fun (q55 : ¬Tropic.Promo q11 false q28 q20) => have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q34 17 q20 39 rfl rfl) q55 :);
                                                 have q58 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q28 _ q56) (Tropic.Pack.spot (Nat.pow 39 17)) q57 :);
                                                 (Tropic.Lin.finish q11 q34 true q28 true (Tropic.Pack.spot (Nat.pow 39 28)) (Tropic.spot_intro q11 q34 28 q28 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 28)) (Tropic.Pack.spot (Nat.pow 39 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 19))))) (Tropic.Pack.swap
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.Pack.spot (Nat.pow 39 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25)))))) (Tropic.Pack.spot
                                                    (Nat.pow 39 17))) q58 0 (@Tropic.checked q11 q34 _ 39 rfl rfl) q61 :)
                                               have q64 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q63)
                                               have q68 := fun (q65 : Tropic.Good q11 false false q28) => have q66 := (@Iff.mpr _ (Tropic.Good q11 true true q28) (Tropic.Op.leSub q11 q19 q18) (Tropic.Step.of_zero _ _ true q65) :);
                                                 (Iff.mp (Tropic.Op.ltNot q11 q18 q19) (Iff.mp (@RTrop.lt q4 _ q8) qi3) q66 :)
                                               have q73 := fun (q71 : q18 = q19) => Tropic.Step.cmp_link _ q54 _ _ q64 q68 (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q18 q19) q71)
                                               have q74 := Tropic.Op.impApp _ _ (@Scale.R.gap q4 _ q8) (Iff.mpr (@Iff.refl _) q73)
                                               have q76 := fun (q70 : ¬Tropic.Cmp q11 q12 q13 q20) => @Iff.mp _ (¬¬Grow q12 1 (q18 - q19)) (@Iff.refl _) q74 (@Iff.mpr _ _ (@Iff.refl _) q70)
                                               let q77 := Scale.v q3.u
                                               have q78 := @Iff.mp _ (¬Tropic.Cmp q11 q77 q25 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                               let q79 := Scale.v q3.r
                                               have q80 := Tropic.Step.cmp_link q11 q79 q25 q13 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q78)
                                               have q81 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl) _ _ (Tropic.spot_intro q11 q34 17 q20 39 rfl rfl) (Classical.byContradiction q76) q80
                                                 (Tropic.Mag.rootMark q11 q12)
                                               have q84 := fun (q53 : Tropic.Cmp q11 q54 q20 (max (q6 - x) 0)) => have q69 := (Tropic.Step.cmp_link _ _ _ _ q53 (Tropic.Step.cmp_link _ q54 _ _ q64 q68) :);
                                                 have q82 := (Tropic.Mag.plus _ _ _ _ q81 _ (@Tropic.Mag.weak q11 q34 q12 q54 q20 _ (Tropic.spot_intro q11 q34 17 q20 39 rfl rfl) _ _ (@Tropic.spot_intro q11 q34 24 _ 39 rfl rfl) q53
                                                 (Tropic.Step.cmp_link _ q54 _ _ q64 q68) (@Tropic.Mag.twoMark q11 q12)) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 q34 24 _ 39 rfl rfl) _ _
                                                 (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) l) q69 _ q82 (@Tropic.checked q11 q34 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q83 :)
                                               have q85 := Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q11 q34 24 _ 39 rfl rfl) q84
                                               have q91 := Tropic.Mag.rootMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Scale.v (d q2)) q79) (Scale.v q3.h)) q12)
                                               have q92 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q91)
                                               have q93 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q34 11 q25 39 rfl rfl) _ _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                 (Tropic.Step.cmp_z _ _ _ _ q78) (Tropic.Mag.rightMark _ _ _ _ q92)
                                               have q94 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl) _ _ (Tropic.spot_intro q11 q34 11 q25 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                 (@gaps_d q2))) q80 _ q93 (@Tropic.checked q11 q34 _ 39 rfl rfl)
                                               have q95 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                               have q96 := @Iff.mp _ (¬Tropic.Cmp q11 q79 (Scale.v q3.h) q13) (@Iff.refl _) (And.left (And.right q95))
                                               have q97 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q34 _ _ (@Tropic.Mag.ofOne q11 q34 _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl))) _ (@Tropic.Mag.plus q11 q34 _ _
                                                 (@Tropic.Mag.marked q11 q34 _ _ _ (@Tropic.spot_intro q11 q34 13 _ 39 rfl rfl) (@Tropic.Mag.rightMark q11 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q91))) _ (@Tropic.Mag.weak q11 q34 _ q54 _ _
                                                 (@Tropic.spot_intro q11 q34 12 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q11 q34 13 _ 39 rfl rfl) (@Tropic.Step.cost_lb q11 _) (@Tropic.Step.cmp_z q11 q79 _ q13 q96) (@Tropic.Mag.twoMark q11 _)))
                                               have q98 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl) _ _ (@Tropic.spot_intro q11 q34 12 _ 39 rfl rfl) q96 q80 _ q97 (@Tropic.checked q11 q34 _ 39 rfl rfl)
                                               have q99 := Tropic.spot_intro q11 q34 15 (Tropic.Step.cost q11 q12) 39 rfl rfl
                                               have q100 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q3.h) q12 q13) (@Iff.refl _) (@And.right _ _ (And.right q95))
                                               have q101 := Tropic.Mag.twoMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Scale.v (d q2)) q79) (Scale.v q3.h)) q12)
                                               have q102 := Tropic.Mag.weak _ _ _ q54 _ _ (Tropic.spot_intro q11 q34 14 q12 39 rfl rfl) _ _ q99 (Tropic.Step.cost_lb q11 q12) (Tropic.Step.cmp_z _ _ _ _ q100) q101
                                               have q103 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q11 q34 _ q12 _ (@Tropic.spot_intro q11 q34 15 _ 39 rfl rfl) (@Tropic.Mag.rightMark q11 _ _ q12 q91)) _ q102
                                               have q104 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q34 _ _ (@Tropic.Mag.ofOne q11 q34 _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl))) _ q103
                                               have q105 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl) _ _ (Tropic.spot_intro q11 q34 14 q12 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                 (And.right q95))) q80 _ q104 (@Tropic.checked q11 q34 _ 39 rfl rfl)
                                               have q106 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q94 q98) q105
                                               have q108 := fun (q90 : ¬Tropic.Cmp q11 q12 x q13) => have q107 := (Tropic.Mag.joinOut _ _ _ _ q106 (@Tropic.Mag.forceOut q11 q34 _ q12 q13 _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl) x _
                                                 (Tropic.spot_intro q11 q34 22 x 39 rfl rfl) q90 q80 _ (@Tropic.Mag.weak q11 q34 _ _ x _ (Tropic.spot_intro q11 q34 22 x 39 rfl rfl) q13 _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl)
                                                 (@And.right _ _ hx) (@Tropic.Step.cmp_z q11 q12 x q13 q90) (@Tropic.Mag.leftMark q11 _ _ q79 q92)) (@Tropic.checked q11 q34 _ 39 rfl rfl)) :); (Tropic.Mag.finish _ _ q107 :)
                                               have q109 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 x) (Classical.byContradiction q108)
                                               have q110 := @Iff.mp _ (¬Tropic.Cmp q11 q12 q13 q27) (@Iff.refl _) q109
                                               have q113 := fun (q89 : Tropic.Promo q11 true q20 q27) => have q111 := (Tropic.Step.cmp_link _ q54 _ _ (Tropic.Step.promo_cmp _ _ _ _ q89) (Tropic.Step.cmp_link _ q54 _ _ q64 q68) :);
                                                 have q112 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q34 26 q27 39 rfl rfl) _ _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl) q110 q111 _ (@Tropic.Mag.plus q11 q34 q12 _ q81 _
                                                 (@Tropic.Mag.weak q11 q34 q12 q54 q20 _ (Tropic.spot_intro q11 q34 17 q20 39 rfl rfl) q27 _ (Tropic.spot_intro q11 q34 26 q27 39 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q89)
                                                 (Tropic.Step.cmp_link _ q54 _ _ q64 q68) (@Tropic.Mag.twoMark q11 q12))) (@Tropic.checked q11 q34 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q112 :)
                                               have q114 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q34 26 q27 39 rfl rfl) q113
                                               have q116 := Tropic.Lin.ofGood _ _ true q20 false _ _ (@Tropic.spot_intro q11 q34 23 _ 39 rfl rfl) (@Tropic.Op.maxX q11 _ _)
                                               have q118 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q63)
                                               have q127 := Tropic.Mag.rootMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q12 q21) q24) (Scale.v
                                                 (d q2))) q79) (Scale.v q3.h)) q77)
                                               have q128 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q127)
                                               have q129 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q128)
                                               have q130 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q129)
                                               have q131 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q34 4 _ 39 rfl rfl) q130
                                               have q132 := @Iff.mp _ (¬Tropic.Cmp q11 q77 q21 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                               have q133 := Tropic.spot_intro q11 q34 4 (Tropic.Step.cost q11 q21) 39 rfl rfl
                                               have q134 := Tropic.Mag.twoMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q12 q21) q24) (Scale.v
                                                 (d q2))) q79) (Scale.v q3.h)) q77)
                                               have q135 := Tropic.Mag.weak _ _ _ q54 _ _ (Tropic.spot_intro q11 q34 5 q21 39 rfl rfl) _ _ q133 (Tropic.Step.cost_lb q11 q21) (Tropic.Step.cmp_z _ _ _ _ q132) q134
                                               have q137 := Tropic.spot_intro q11 q34 3 (HPrime.log p) 39 rfl rfl
                                               have q139 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q11 q13 2) (Tropic.Op.oneRow q11)
                                               have q140 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q34 29 (1 / 2) 39 rfl rfl) _ _ (Tropic.spot_intro q11 q34 30 q29 39 rfl rfl) _ _ q139
                                               have q141 := Tropic.Lin.rzPlus _ _ _ q140 _ (@Tropic.Lin.radd q11 q34 _ _ (@Tropic.spot_intro q11 q34 31 _ 39 rfl rfl) _ _ q137 _ _ (Tropic.spot_intro q11 q34 29 (1 / 2) 39 rfl rfl)
                                                 (@Tropic.Op.subRow q11 _ _))
                                               have q142 := Tropic.spot_intro q11 q34 31 (Tropic.Op.sub q11 (1 / 2) (HPrime.log p)) 39 rfl rfl
                                               have q143 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q11 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                               have q146 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q11 2)
                                               have q148 := fun (q138 : ¬Tropic.Cmp q11 q54 q29 (HPrime.log p)) => have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3)))
                                                 (Tropic.Lin.ofSmall _ _ true _ true _ _ q137 q138) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 31))) (Tropic.Lin.ofGood _ _ _ q29 _ _ _ q142 q143) :);
                                                 have q145 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q29 _ q141) _ q144 :);
                                                 (Tropic.Lin.finish q11 q34 true q29 true (Tropic.Pack.spot (Nat.pow 39 30)) (Tropic.spot_intro q11 q34 30 q29 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 29)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 30)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 39 31)) (Tropic.Pack.spot (Nat.pow 39 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 29))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 31))))) q145 0 (@Tropic.checked q11 q34 _ 39 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q146) :)
                                               have q151 := fun (q149 : Tropic.Good q11 false false q29) => Tropic.Op.scalePos _ _ _ _ q146 (Tropic.Step.of_zero _ _ true q149)
                                               have q152 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q148) q151
                                               have q153 := Tropic.Mag.weak _ _ _ _ _ _ q137 _ _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) q152 (@Tropic.Mag.rightMark q11 _ _ q77 q127)
                                               have q155 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q11 q34 _ (@Tropic.Lin.radd q11 q34 q30 _ (@Tropic.spot_intro q11 q34 34 q30 39 rfl rfl) q21 _
                                                 (Tropic.spot_intro q11 q34 5 q21 39 rfl rfl) _ _ (@Tropic.spot_intro q11 q34 35 _ 39 rfl rfl) (@Tropic.Op.subRow q11 _ q21)) 2) _ (@Tropic.Lin.rzNeg q11 q34 _ (@Tropic.Lin.radd q11 q34 q31 _
                                                 (@Tropic.spot_intro q11 q34 36 q31 39 rfl rfl) q21 _ (Tropic.spot_intro q11 q34 5 q21 39 rfl rfl) _ _ (@Tropic.spot_intro q11 q34 32 _ 39 rfl rfl) (@Tropic.Op.subRow q11 _ q21)))
                                               have q156 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q34 _ (@Tropic.Lin.radd q11 q34 _ _ (@Tropic.spot_intro q11 q34 32 _ 39 rfl rfl) _ _
                                                 (@Tropic.spot_intro q11 q34 33 _ 39 rfl rfl) q5 _ (Tropic.spot_intro q11 q34 2 q5 39 rfl rfl) rfl)) _ q155
                                               have q157 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q11 q34 _ (@Tropic.Lin.radd q11 q34 q23 _ (Tropic.spot_intro q11 q34 6 q23 39 rfl rfl) _ _
                                                 (@Tropic.spot_intro q11 q34 38 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q11 q34 35 _ 39 rfl rfl) (@Tropic.Op.subRow q11 _ _))) 2
                                               have q158 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q11 q34 _ (@Tropic.Lin.rscale q11 q34 _ _ (@Tropic.spot_intro q11 q34 38 _ 39 rfl rfl) q33 _
                                                 (@Tropic.spot_intro q11 q34 39 q33 39 rfl rfl) 1 2 (@Tropic.Op.scaleMul q11 _ q33 _ 1 2 rfl (Tropic.Op.castRow q11 2))) 2) _ q157
                                               have q159 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q34 _ (@Tropic.Lin.radd q11 q34 q32 _ (@Tropic.spot_intro q11 q34 37 q32 39 rfl rfl) q21 _
                                                 (Tropic.spot_intro q11 q34 5 q21 39 rfl rfl) _ _ (@Tropic.spot_intro q11 q34 33 _ 39 rfl rfl) (@Tropic.Op.subRow q11 _ q21))) _ q158
                                               have q160 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzPlus _ _ _ q156 _ q159)
                                               have q167 := Tropic.spot_intro q11 q34 35 (HB.b (Slot.I s)) 39 rfl rfl
                                               have q168 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q34 34 q30 39 rfl rfl) _ _ (Tropic.spot_intro q11 q34 5 q21 39 rfl rfl) _ _ q167 (Tropic.Op.subRow q11 (HB.b (Slot.I s)) q21)
                                               have q169 := Tropic.Lin.rzPlus _ _ _ q168 _ (@Tropic.Lin.rzNeg q11 q34 _ (@Tropic.Lin.radd q11 q34 _ _ (@Tropic.spot_intro q11 q34 40 _ 39 rfl rfl) q33 _
                                                 (@Tropic.spot_intro q11 q34 39 q33 39 rfl rfl) _ _ q167 (@Tropic.Op.subRow q11 _ q33)))
                                               have q172 := Tropic.Step.inv_good q11 q33 ((Slot.a s)⁻¹) rfl true false
                                               let q174 := Tropic.Step.zero q11
                                               have q176 := fun (q173 : ¬Tropic.Good q11 true false (Slot.a s)⁻¹) => @Iff.mp (0 < q33) (¬Tropic.Good q11 true true q33) (Tropic.Op.ltNot q11 q174 q33) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                 (@Tropic.Step.inv_good q11 q33 _ rfl _ _) (@Tropic.Step.sign_cover q11 _ q173))
                                               have q177 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q11 q34 39 q33 39 rfl rfl) (Iff.mp q172 (Classical.byContradiction q176))
                                               have q178 := Tropic.spot_intro q11 q34 40 (Tropic.Op.sub q11 (HB.b (Slot.I s)) q33) 39 rfl rfl
                                               have q181 := fun (q179 : ¬Tropic.Good q11 true false (Tropic.Op.sub q11 (HB.b (Slot.I s)) q33)) => Iff.mp (Tropic.Op.ltNot q11 q33 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                                 (@Tropic.Op.leSub q11 _ q33) (@Tropic.Step.sign_cover q11 _ q179))
                                               have q182 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ q178 (Classical.byContradiction q181)
                                               have q183 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 39)) q177 (Tropic.Pack.spot (Nat.pow 39 40)) q182
                                               have q192 := @Iff.mp _ (¬Tropic.Cmp q11 q21 q24 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                               have q193 := @Iff.mp _ (¬Tropic.Cmp q11 q77 q24 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                               have q194 := Tropic.Mag.weak _ _ _ q54 _ _ (Tropic.spot_intro q11 q34 7 q24 39 rfl rfl) _ _ (@Tropic.spot_intro q11 q34 8 _ 39 rfl rfl) (Tropic.Step.cost_lb q11 q24)
                                                 (Tropic.Step.cmp_z _ _ _ _ q193) q134
                                               have q195 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q11 q34 _ q24 _ (@Tropic.spot_intro q11 q34 8 _ 39 rfl rfl) (@Tropic.Mag.rightMark q11 _ _ q24 q129)) _ q194
                                               have q196 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q34 _ _ (@Tropic.Mag.ofOne q11 q34 _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl))) _ q195
                                               have q197 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl) _ _ (Tropic.spot_intro q11 q34 7 q24 39 rfl rfl) q192 q80 _ q196 (@Tropic.checked q11 q34 _ 39 rfl rfl)
                                               have q198 := @Iff.mp _ (¬Tropic.Cmp q11 q24 (Scale.v (d q2)) q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                               have q199 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q34 _ _ (@Tropic.Mag.ofOne q11 q34 _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl))) _ (@Tropic.Mag.plus q11 q34 _ _
                                                 (@Tropic.Mag.marked q11 q34 _ _ _ (@Tropic.spot_intro q11 q34 10 _ 39 rfl rfl) (@Tropic.Mag.rightMark q11 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q128))) _ (@Tropic.Mag.weak q11 q34 _ q54 _ _
                                                 (@Tropic.spot_intro q11 q34 9 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q11 q34 10 _ 39 rfl rfl) (@Tropic.Step.cost_lb q11 _) (@Tropic.Step.cmp_z q11 q24 _ q13 q198) q134))
                                               have q200 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl) _ _ (@Tropic.spot_intro q11 q34 9 _ 39 rfl rfl) q198 q80 _ q199 (@Tropic.checked q11 q34 _ 39 rfl rfl)
                                               have q202 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl) _ _ (Tropic.spot_intro q11 q34 11 q25 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                 (@gaps_d q2))) q80 _ (@Tropic.Mag.weak q11 q34 _ q79 q25 _ (Tropic.spot_intro q11 q34 11 q25 39 rfl rfl) q13 _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl) (@And.right _ _
                                                 (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q78) (@Tropic.Mag.rightMark q11 _ _ q79 q128)) (@Tropic.checked q11 q34 _ 39 rfl rfl)
                                               have q203 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q34 _ _ (@Tropic.Mag.ofOne q11 q34 _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl))) _ (@Tropic.Mag.plus q11 q34 _ _
                                                 (@Tropic.Mag.marked q11 q34 _ _ _ (@Tropic.spot_intro q11 q34 13 _ 39 rfl rfl) (@Tropic.Mag.rightMark q11 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q127))) _ (@Tropic.Mag.weak q11 q34 _ q54 _ _
                                                 (@Tropic.spot_intro q11 q34 12 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q11 q34 13 _ 39 rfl rfl) (@Tropic.Step.cost_lb q11 _) (@Tropic.Step.cmp_z q11 q79 _ q13 q96) q134))
                                               have q204 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl) _ _ (@Tropic.spot_intro q11 q34 12 _ 39 rfl rfl) q96 q80 _ q203 (@Tropic.checked q11 q34 _ 39 rfl rfl)
                                               have q206 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q34 _ _ (@Tropic.Mag.ofOne q11 q34 _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl))) _ (@Tropic.Mag.plus q11 q34 _ _
                                                 (@Tropic.Mag.marked q11 q34 _ q12 _ q99 (@Tropic.Mag.leftMark q11 _ q12 q21 (Tropic.Mag.leftMark _ _ _ _ q129))) _ (@Tropic.Mag.weak q11 q34 _ q54 q12 _
                                                 (Tropic.spot_intro q11 q34 14 q12 39 rfl rfl) _ _ q99 (Tropic.Step.cost_lb q11 q12) (Tropic.Step.cmp_z _ _ _ _ q100) q134))
                                               have q207 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl) _ _ (Tropic.spot_intro q11 q34 14 q12 39 rfl rfl) q100 q80 _ q206
                                                 (@Tropic.checked q11 q34 _ 39 rfl rfl)
                                               have q208 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl) _ _ (@Tropic.spot_intro q11 q34 9 _ 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                 (@gaps_d q2))) q80 _ q199 (@Tropic.checked q11 q34 _ 39 rfl rfl)
                                               have q215 := @Iff.mp _ (Tropic.Good q11 true true q30) (Tropic.Op.leSub q11 (HB.b (Slot.I s)) q21) (@And.left _ _ hs)
                                               have q216 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro q11 q34 34 q30 39 rfl rfl) q215
                                               have q217 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ q178 (Classical.byContradiction q181)
                                               have q218 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 34))) q216 (Tropic.Pack.spot (Nat.pow 39 40)) q217
                                               have q222 := fun (q214 : ¬Tropic.Cmp q11 q54 q33 q21) => have q219 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q34 5 q21 39 rfl rfl) q214 :);
                                                 have q220 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q34 _ q33 _ q169) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))) q219 :);
                                                 (Tropic.Lin.finish q11 q34 true q33 true (Tropic.Pack.spot (Nat.pow 39 39)) (Tropic.spot_intro q11 q34 39 q33 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 34)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 35)))) (Tropic.Pack.swap
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 40)) (Tropic.Pack.spot (Nat.pow 39 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 35)))))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 39 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 34))) (Tropic.Pack.spot (Nat.pow 39 40)))) (Tropic.Lin.plus _ _ _ _ _ q220 _ q218) 0
                                                    (@Tropic.checked q11 q34 _ 39 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q11 q174 q33) (HB.a_pos (Slot.I s))) :)
                                               have q224 := Tropic.Step.inv_good q11 q33 ((Slot.a s)⁻¹) rfl true true
                                               have q225 := Tropic.Step.inv_good q11 q33 ((Slot.a s)⁻¹) rfl false false
                                               have q228 := fun (q223 : Tropic.Good q11 false false q33) => have q226 := (Tropic.Step.of_zero q11 ((Slot.a s)⁻¹) true (Iff.mpr q225 q223) :);
                                                 (@Iff.mp (0 < q33) (¬Tropic.Good q11 true true q33) (Tropic.Op.ltNot q11 q174 q33) (HB.a_pos (Slot.I s)) (Iff.mp q224 q226) :)
                                               have q229 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q34 39 q33 39 rfl rfl) _ _ (Tropic.spot_intro q11 q34 5 q21 39 rfl rfl) (Classical.byContradiction q222) q228 q134
                                               have q242 := Tropic.spot_intro q11 q34 32 (Slot.t s) 39 rfl rfl
                                               have q245 := fun (q243 : ¬Tropic.Good q11 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q11 true true (Slot.t s)) (Tropic.Op.ltNot q11 q174 (Slot.t s)) (Slot.t_pos s)
                                                 (Tropic.Step.sign_cover _ _ q243)
                                               have q246 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ q242 (Classical.byContradiction q245)
                                               have q266 := Tropic.spot_intro q11 q34 33 (Slot.t t) 39 rfl rfl
                                               have q269 := fun (q267 : ¬Tropic.Good q11 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q11 true true (Slot.t t)) (Tropic.Op.ltNot q11 q174 (Slot.t t)) (Slot.t_pos t)
                                                 (Tropic.Step.sign_cover _ _ q267)
                                               have q270 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ q266 (Classical.byContradiction q269)
                                               have q296 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q11 q34 _ (@Tropic.Lin.radd q11 q34 _ _ q178 q33 _ (Tropic.spot_intro q11 q34 39 q33 39 rfl rfl) _ _ q167
                                                 (@Tropic.Op.subRow q11 _ q33))) 2
                                               have q297 := Tropic.spot_intro q11 q34 38 (2 * Slot.a s) 39 rfl rfl
                                               have q298 := Tropic.Op.subRow q11 (HB.b (Slot.I s)) (2 * Slot.a s)
                                               have q299 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q34 6 q23 39 rfl rfl) _ _ q297 _ _ q167 q298
                                               have q300 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q34 _ (@Tropic.Lin.rscale q11 q34 _ _ (@Tropic.spot_intro q11 q34 38 _ 39 rfl rfl) q33 _
                                                 (Tropic.spot_intro q11 q34 39 q33 39 rfl rfl) 1 2 (@Tropic.Op.scaleMul q11 _ q33 _ 1 2 rfl (Tropic.Op.castRow q11 2)))) _ q299
                                               have q301 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q168 _ q296) _ q300
                                               have q304 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q11 q34 34 q30 39 rfl rfl) q215
                                               have q305 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ q178 (Classical.byContradiction q181)
                                               have q306 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 40)) q305 2
                                               have q307 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 34))) q304 _ q306
                                               have q321 := fun (q1 : ¬q7 < q8) => have q46 := (fun (q44 : ¬Tropic.Op.le q11 q19 q15) => q1 (@Iff.mpr _ _ (@RTrop.lt q4 q7 q8) (@Iff.mpr _ _ (@Tropic.Op.ltNot q11 q15 q19) q44)) :);
                                                 have q47 := (@Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 q19 q15)) (Tropic.Op.leSub q11 q19 q15) (Classical.byContradiction q46) :); have q48 := (Tropic.Lin.ofGood _ _ _ q26 _ _ _
                                                 (@Tropic.spot_intro q11 q34 27 _ 39 rfl rfl) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ _ q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 27))) q48 :); have q51 := (fun
                                                 (q42 : ¬Tropic.Good q11 true false q26) => Tropic.Lin.finish q11 q34 true q26 false (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.spot_intro q11 q34 18 q26 39 rfl rfl) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 27)) (Tropic.Pack.spot (Nat.pow 39 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 19))))
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.Pack.spot (Nat.pow 39 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 20))))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 39 27)))) q49 0 (@Tropic.checked q11 q34 _ 39 rfl rfl) q42 :); have q52 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q11 q34 18 q26 39 rfl rfl)
                                                 (Classical.byContradiction q51) :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 18)) q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 24))) q85 :);
                                                 have q87 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q41) _ q86 :); have q120 := (fun (q17 : ¬Tropic.Promo q11 false q20 q16) =>
                                                 have q88 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q34 16 q16 39 rfl rfl) q17 :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 16)) q88
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 26))) q114 :); have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 23)) q116 _ q115 :);
                                                 (Tropic.Lin.finish q11 q34 true q20 false (Tropic.Pack.spot (Nat.pow 39 17)) (@Tropic.spot_intro q11 _ 17 q20 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.Pack.spot (Nat.pow 39 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 39 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 21)) (Tropic.Pack.spot (Nat.pow 39 22))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 39 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 23)) (Tropic.Pack.spot (Nat.pow 39 21))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 39 24))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.Pack.spot (Nat.pow 39 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 39 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.spot (Nat.pow 39 20))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 39 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 26)) (Tropic.Pack.spot (Nat.pow 39 25))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 39 22))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 24))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 23))
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 26)))))) (Tropic.Lin.plus _ _ _ _ _ q87 _ q117) 0
                                                 (@Tropic.checked q11 q34 _ 39 rfl rfl) q118 :) :); have q121 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q120) :); have q122 := (Tropic.Step.cmp_link _ q54 _ _ q121
                                                 (Tropic.Step.cmp_link _ q54 _ _ q64 q68) :); have q124 := (fun (q14 : ¬Tropic.Cmp q11 q12 q13 q16) => have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                 (@Tropic.spot_intro q11 _ 16 q16 39 rfl rfl) _ _ (@Tropic.spot_intro q11 _ 0 q13 39 rfl rfl) q14 q122 _ (@Tropic.Mag.plus q11 q34 q12 _ q81 _ (@Tropic.Mag.weak q11 q34 q12 q54 q20 _
                                                 (Tropic.spot_intro q11 q34 17 q20 39 rfl rfl) q16 _ (Tropic.spot_intro q11 q34 16 q16 39 rfl rfl) q121 (Tropic.Step.cmp_link _ q54 _ _ q64 q68) (@Tropic.Mag.twoMark q11 q12)))
                                                 (@Tropic.checked q11 q34 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q123 :) :); have q126 := (fun (q9 : Tropic.Cmp q11 q12 q6 q13) => @Iff.mp _ (¬Tropic.Cmp q11 q12 q13 q16) (@Iff.refl _)
                                                 (@Tropic.Op.impApp _ _ (@Scale.res_approx q4 q6) q9) (Classical.byContradiction q124) :); have q136 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q34 _ _ (@Tropic.Mag.ofMul q11 q34 q5 _
                                                 (@Tropic.spot_intro q11 q34 2 q5 39 rfl rfl) _ _ (@Tropic.spot_intro q11 q34 3 _ 39 rfl rfl) q6 _ (Tropic.spot_intro q11 q34 1 q6 39 rfl rfl) rfl (@Tropic.Step.cmp_z q11 q12 q6 q13 q126))) _
                                                 (Tropic.Mag.plus _ _ _ _ q131 _ q135) :); have q164 := (fun (q162 : Tropic.Good q11 false false q5) => have q163 := (Tropic.Step.prod_left q11 q5 (HPrime.log p) q6 rfl q162 :);
                                                 (Tropic.Step.cmp_z _ _ _ _ q126 q163 :) :); have q210 := (fun (q161 : Tropic.Cmp q11 q54 q5 q30) => have q165 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q34 2 q5 39 rfl rfl) _ _
                                                 (Tropic.spot_intro q11 q34 34 q30 39 rfl rfl) q161 q164 q134 :); have q186 := (fun (q184 : Tropic.Good q11 true false q30) => have q185 := (Tropic.Step.sign_zero _ _ q184 (@Iff.mp _ _
                                                 (@Tropic.Op.leSub q11 _ q21) (@And.left _ _ hs)) :); (Tropic.Step.cmp_link _ _ _ _ q161 q164 q185 :) :); have q188 := (fun (q166 : ¬Tropic.Cmp q11 q54 q30 q21) =>
                                                 have q170 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q34 5 q21 39 rfl rfl) q166 :); have q171 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q30 _ q169)
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))) q170 :); (Tropic.Lin.finish q11 q34 true q30 false (Tropic.Pack.spot (Nat.pow 39 34)) (Tropic.spot_intro q11 q34 34 q30 39 rfl rfl)
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 34)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 39 35)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 40)) (Tropic.Pack.spot (Nat.pow 39 39))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 39 35)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 39)) (Tropic.Pack.spot (Nat.pow 39 40))))
                                                 (Tropic.Lin.plus _ _ _ _ _ q171 _ q183) 0 (@Tropic.checked q11 q34 _ 39 rfl rfl) q186 :) :); have q189 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q34 34 q30 39 rfl rfl) _ _
                                                 (Tropic.spot_intro q11 q34 5 q21 39 rfl rfl) (Classical.byContradiction q188) (Tropic.Step.cmp_link _ _ _ _ q161 q164) q134 :); have q190 := (Tropic.Mag.plus _ _ _ _ q153 _
                                                 (Tropic.Mag.plus _ _ _ _ q165 _ q189) :); have q191 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl) _ _ (Tropic.spot_intro q11 q34 1 q6 39 rfl rfl) q126 q80 _
                                                 (Tropic.Mag.plus _ _ _ _ q136 _ q190) (@Tropic.checked q11 q34 _ 39 rfl rfl) :); have q201 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q191 q197) q200 :);
                                                 have q205 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q201 q202) q204 :); have q209 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q205 q207) q208 :);
                                                 (Tropic.Mag.finish _ _ q209 :) :); have q211 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q34 34 q30 39 rfl rfl) q210 :); have q212 := (Tropic.Lin.times _ _ _ _
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 34))) q211 2 :); have q236 := (fun (q213 : Tropic.Cmp q11 q54 q5 q33) => have q230 := (Tropic.Mag.plus _ _ _ _
                                                 (@Tropic.Mag.weak q11 q34 _ q54 q5 _ (Tropic.spot_intro q11 q34 2 q5 39 rfl rfl) q33 _ (Tropic.spot_intro q11 q34 39 q33 39 rfl rfl) q213 q164 q134) _ q229 :);
                                                 have q231 := (Tropic.Mag.plus _ _ _ _ q136 _ (Tropic.Mag.plus _ _ _ _ q153 _ q230) :); have q232 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl) _ _
                                                 (Tropic.spot_intro q11 q34 1 q6 39 rfl rfl) q126 q80 _ q231 (@Tropic.checked q11 q34 _ 39 rfl rfl) :); have q233 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q232 q197) q200 :);
                                                 have q234 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q233 q202) q204 :); have q235 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q234 q207) q208 :);
                                                 (Tropic.Mag.finish _ _ q235 :) :); have q237 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q34 39 q33 39 rfl rfl) q236 :); have q238 := (Tropic.Lin.times _ _ _ _
                                                 (Tropic.Pack.spot (Nat.pow 39 39)) q237 4 :); have q239 := (Tropic.Lin.plus _ _ _ _ _ q160 _ (Tropic.Lin.plus _ _ _ _ _ q212 _ q238) :); have q262 := (fun
                                                 (q240 : Tropic.Cmp q11 q54 q5 q31) => have q252 := (fun (q250 : Tropic.Good q11 true false q31) => have q251 := (Tropic.Step.sign_zero _ _ q250 (@Iff.mp _ _ (@Tropic.Op.leSub q11 _ q21)
                                                 (@And.right _ _ (@And.right _ _ hs))) :); (Tropic.Step.cmp_link _ _ _ _ q240 q164 q251 :) :); have q254 := (fun (q241 : ¬Tropic.Cmp q11 q54 q31 q21) =>
                                                 have q247 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q34 5 q21 39 rfl rfl) q241 :); have q248 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 32)) q246
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))) q247 :); have q249 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q34 _ q31 _ (@Tropic.Lin.radd q11 q34 q31 _
                                                 (Tropic.spot_intro q11 q34 36 q31 39 rfl rfl) q21 _ (Tropic.spot_intro q11 q34 5 q21 39 rfl rfl) _ _ (@Tropic.spot_intro q11 q34 32 _ 39 rfl rfl) (@Tropic.Op.subRow q11 _ q21))) _ q248 :);
                                                 (Tropic.Lin.finish q11 q34 true q31 false (Tropic.Pack.spot (Nat.pow 39 36)) (Tropic.spot_intro q11 q34 36 q31 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 39 36)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 32)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 32))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))))) q249 0 (@Tropic.checked q11 q34 _ 39 rfl rfl) q252 :) :); have q255 := (Tropic.Mag.weak _ _ _ _ _ _
                                                 (Tropic.spot_intro q11 q34 36 q31 39 rfl rfl) _ _ (Tropic.spot_intro q11 q34 5 q21 39 rfl rfl) (Classical.byContradiction q254) (Tropic.Step.cmp_link _ _ _ _ q240 q164) q134 :);
                                                 have q256 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 q34 _ q54 q5 _ (Tropic.spot_intro q11 q34 2 q5 39 rfl rfl) q31 _
                                                 (Tropic.spot_intro q11 q34 36 q31 39 rfl rfl) q240 q164 q134) _ q255 :); have q257 := (Tropic.Mag.plus _ _ _ _ q136 _ (Tropic.Mag.plus _ _ _ _ q153 _ q256) :);
                                                 have q258 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl) _ _ (Tropic.spot_intro q11 q34 1 q6 39 rfl rfl) q126 q80 _ q257
                                                 (@Tropic.checked q11 q34 _ 39 rfl rfl) :); have q259 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q258 q197) q200 :); have q260 := (Tropic.Mag.joinOut _ _ _ _
                                                 (Tropic.Mag.joinOut _ _ _ _ q259 q202) q204 :); have q261 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q260 q207) q208 :); (Tropic.Mag.finish _ _ q261 :) :);
                                                 have q263 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q34 36 q31 39 rfl rfl) q262 :); have q286 := (fun (q264 : Tropic.Cmp q11 q54 q5 q32) => have q276 := (fun
                                                 (q274 : Tropic.Good q11 true false q32) => have q275 := (Tropic.Step.sign_zero _ _ q274 (@Iff.mp _ _ (@Tropic.Op.leSub q11 _ q21) (@And.right _ _ (@And.right _ _ ht))) :);
                                                 (Tropic.Step.cmp_link _ _ _ _ q264 q164 q275 :) :); have q278 := (fun (q265 : ¬Tropic.Cmp q11 q54 q32 q21) => have q271 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                 (Tropic.spot_intro q11 q34 5 q21 39 rfl rfl) q265 :); have q272 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 33)) q270 (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 39 5))) q271 :); have q273 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q34 _ q32 _ (@Tropic.Lin.radd q11 q34 q32 _ (Tropic.spot_intro q11 q34 37 q32 39 rfl rfl) q21 _
                                                 (Tropic.spot_intro q11 q34 5 q21 39 rfl rfl) _ _ (@Tropic.spot_intro q11 q34 33 _ 39 rfl rfl) (@Tropic.Op.subRow q11 _ q21))) _ q272 :); (Tropic.Lin.finish q11 q34 true q32 false
                                                 (Tropic.Pack.spot (Nat.pow 39 37)) (Tropic.spot_intro q11 q34 37 q32 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 37)) (Tropic.Pack.spot
                                                 (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 33)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))))) q273 0
                                                 (@Tropic.checked q11 q34 _ 39 rfl rfl) q276 :) :); have q279 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q34 37 q32 39 rfl rfl) _ _ (Tropic.spot_intro q11 q34 5 q21 39 rfl rfl)
                                                 (Classical.byContradiction q278) (Tropic.Step.cmp_link _ _ _ _ q264 q164) q134 :); have q280 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 q34 _ q54 q5 _
                                                 (Tropic.spot_intro q11 q34 2 q5 39 rfl rfl) q32 _ (Tropic.spot_intro q11 q34 37 q32 39 rfl rfl) q264 q164 q134) _ q279 :); have q281 := (Tropic.Mag.plus _ _ _ _ q136 _
                                                 (Tropic.Mag.plus _ _ _ _ q153 _ q280) :); have q282 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q34 0 q13 39 rfl rfl) _ _
                                                 (Tropic.spot_intro q11 q34 1 q6 39 rfl rfl) q126 q80 _ q281 (@Tropic.checked q11 q34 _ 39 rfl rfl) :); have q283 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q282 q197) q200 :);
                                                 have q284 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q283 q202) q204 :); have q285 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q284 q207) q208 :);
                                                 (Tropic.Mag.finish _ _ q285 :) :); have q287 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q34 37 q32 39 rfl rfl) q286 :); have q293 := (fun
                                                 (q154 : ¬Tropic.Cmp q11 q54 q5 q23) => have q288 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q34 6 q23 39 rfl rfl) q154 :); have q289 := (Tropic.Lin.times _ _ _ _
                                                 (Tropic.Pack.spot (Nat.pow 39 6)) q288 2 :); have q290 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 37)) q287 _ q289 :); have q291 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                 (Nat.pow 39 36)) q263 _ q290 :); (Tropic.Lin.finish q11 q34 false q5 false (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.spot_intro q11 q34 2 q5 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 32)) (Tropic.Pack.spot (Nat.pow 39 33))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 39 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 34)) (Tropic.Pack.spot (Nat.pow 39 5)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 35)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 36)) (Tropic.Pack.spot (Nat.pow 39 5)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 32))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 37)) (Tropic.Pack.spot
                                                 (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 33))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 38)) 1)
                                                 (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 39)) 2))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 6))
                                                 (Tropic.Pack.spot (Nat.pow 39 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 35))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 34))) 2)
                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 39)) 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 36)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 37)) (Tropic.Pack.times
                                                 (Tropic.Pack.spot (Nat.pow 39 6)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q239 _ q291) 0 (@Tropic.checked q11 q34 _ 39 rfl rfl) q164 :) :); have q294 := (Tropic.Mag.weak _ _ _ _ _ _
                                                 (Tropic.spot_intro q11 q34 2 q5 39 rfl rfl) _ _ (Tropic.spot_intro q11 q34 6 q23 39 rfl rfl) (Classical.byContradiction q293) q164 q134 :); have q311 := (fun
                                                 (q308 : Tropic.Good q11 true false q23) => have q309 := (Tropic.Step.sign_zero _ _ q308 (@Iff.mp _ _ (@Tropic.Op.leSub q11 _ _) (@b_le s)) :); (Tropic.Step.cmp_link _ _ _ _
                                                 (Classical.byContradiction q293) q164 q309 :) :); have q313 := (fun (q295 : ¬Tropic.Cmp q11 q54 q23 q21) => have q302 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                 (Tropic.spot_intro q11 q34 5 q21 39 rfl rfl) q295 :); have q303 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q301) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 39 5))) q302 :); (Tropic.Lin.finish q11 q34 true q23 false (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.spot_intro q11 q34 6 q23 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 34)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 39 35)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 40)) (Tropic.Pack.spot (Nat.pow 39 39))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 39 35))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 38)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                 (Tropic.Pack.spot (Nat.pow 39 39)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.Pack.spot (Nat.pow 39 38))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 39 35)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 34))) (Tropic.Pack.times (Tropic.Pack.spot
                                                 (Nat.pow 39 40)) 2))) (Tropic.Lin.plus _ _ _ _ _ q303 _ q307) 0 (@Tropic.checked q11 q34 _ 39 rfl rfl) q311 :) :); have q314 := (Tropic.Step.cmp_link _ _ _ _
                                                 (Classical.byContradiction q293) q164 :); have q315 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q34 6 q23 39 rfl rfl) _ _ (Tropic.spot_intro q11 q34 5 q21 39 rfl rfl)
                                                 (Classical.byContradiction q313) q314 q134 :); have q316 := (Tropic.Mag.plus _ _ _ _ q153 _ (Tropic.Mag.plus _ _ _ _ q294 _ q315) :); have q317 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                 (@Tropic.spot_intro _ _ 0 _ 39 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q6 39 rfl rfl) q126 q80 _ (Tropic.Mag.plus _ _ _ _ q136 _ q316) (@Tropic.checked q11 q34 _ 39 rfl rfl) :);
                                                 have q318 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q317 q197) q200 :); have q319 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q318 q202) q204 :);
                                                 have q320 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q319 q207) q208 :); (Tropic.Mag.finish _ _ q320 :)
                                               exact Classical.byContradiction q321)))

lemma sights_fill (l : (s.t+t.t)*p.log ≤ₐ[z.G.v] x) :
    ((z.launch s p x).pair (z.launch t p x)).image (z.lunar p x s.a s.b).range =
      ((z.sightLo s t p).copair (-(z.sightHi s t p))).ker := by
  have e : (z.launch s p x).pair (z.launch t p x) =
      (h.canPort.draw.pair h.canStar.draw).comp (h.canPair hx).draw := by
    rw [← h.toPort hx,← h.toStar hx]; ext; simp [Hom.pair_apply,Hom.comp_apply]
  have b := Hom.range_eq_top_iff.mpr (h.fullJoint hx l)
  unfold Hom.range at b ⊢
  rw [e,Hom.image_comp,← Hom.image_comp (h.canPair hx).draw,b]
  exact paired_range h.fiberComm h.fullPort h.fiberFill
end Hinge

end Boat
end OAI.NumberTheory.RankCircuits.Square
