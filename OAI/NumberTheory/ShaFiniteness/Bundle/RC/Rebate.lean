-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Kit
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Bid

import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Defect
import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Budget

/-!
# Transfer of rebate to realification
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.HeckeWeil.AR Stage Tower WC
set_option synthInstance.maxSize 4096

variable {G : Scale}
  {κ : HX.Sig G} {C : HX G κ}
  {κH : HX.Sig G} {H : HX G κH}
  {t : Roof G} {R : Curve C H t}
  {K : Type} [Field K] [NumberField K]
  {wt : FinPlace K → ℝ}

namespace RCPortal.Deck
variable [H.Rolls] {V : Venue K R}
  {D : Stage} {hotStage : FinPlace K → Stage}
  {M : ∀ v, (hotStage v).Motion}
  {d : Deck V D M}

variable {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj}
  {a : R.Bundle X X'} {b : R.Bundle Y Y'}


namespace Seed
variable {F J : Contour D M} (s : d.Seed a F) (z : d.Seed b J)

theorem sends (v : FinPlace K) (g) :
    ((s.hot v).map (z.hot v) g).Sends (F.base v) (J.base v) := by
  rw [← s.base, ← z.base]
  exact Heat.Link.sends ..

variable {f : X ⟶ₕ Y}

theorem carries [R.Sound] (v : FinPlace K) {g} (h : a.Spec b (std v.1) f g)
    {u y} (le : (s.cold.map z.cold f).map u ≤ y) :
    ((s.hot v).map (z.hot v) g).Carries (F.red v u) (J.red v y) := by
  obtain ⟨U,rfl⟩ := s.cold.cut_surj u
  obtain ⟨T,rfl⟩ := z.cold.cut_surj y
  have e : z.cold.cut (f.image U ⊔ T) = z.cold.cut T := by
    rw [z.cold.cut_sup,s.cold.cut_image z.cold,sup_eq_right.mpr le]
  rw [← e]
  exact Heat.Link.Models.carries (s.red v _) (z.red v _) (h.red_maps le_sup_left)

variable [R.Graded]
    (unit : ∀ v, (M v).unit = 1)
    (weight : ∀ v, wt v = (Module.finrank ℚ K : ℝ)⁻¹)
include unit weight


private theorem defect (v : FinPlace K) {g} (h : a.Spec b (std v.1) f g)
    (U T) (r : ℝ) :
    ∃ x ≤ V.share v (b.red (std v.1) (f.pass U T))
        (g.pass (a.red (std v.1) U) (b.red (std v.1) T)),
      HasSt x (wt v * F.defect J (s.cold.map z.cold f) (s.sends z v g)
        (s.cold.cut U) (z.cold.cut T) r) := by
  unfold Contour.defect
  rcases le_total r 0 with hr|hr
  · have k (w : (J.bar v r).Cut) : len w = 0 := by
      apply le_antisymm _ w.len_nonneg
      refine w.len_le_vol.trans ?_
      have e := (J.base v).down_anti hr
      rw [Lat.down_zero] at e
      rw [Contour.bar, Lat.vol_window,gap,inf_eq_left.mpr e,sub_self,mul_zero]
    rw [k,k,sub_self,mul_zero]
    exact ⟨0,HX.Obj.Sub.leak_nonneg ..,HasSt.zero⟩

  have j := Heat.Link.Models.defect (unit v) (s.base v) (z.base v)
    (((s.hot v).base_down hr).trans (congrArg (fun L => L.down r) (s.base v)))
    (((z.hot v).base_down hr).trans (congrArg (fun L => L.down r) (z.base v)))
    (brief_rollIm _ (HasSt.ofReal G r).bdd)
    (brief_rollIm _ (HasSt.ofReal G r).bdd)
    (s.red v U) (z.red v T) (z.red v (f.pass U T))
    (HX.Hom.image_le.mpr (fun _ _ hx =>
      HX.Hom.mem_preimage.mpr (g.apply_mem_rollIm hx)))
    (h.pass_le U T)
    (s.sends z v g) ((s.sends z v g).down r)
  rw [← s.cold.cut_image z.cold, ← z.cold.cut_sup]
  refine ⟨_, ?_, V.st_share weight v j⟩
  rw [Venue.share, HX.Hom.image_sup]
  -- expand only the outer join
  rw [HX.Hom.image_sup _ ((g.image _) ⊔ _) _]
  refine (HX.Obj.Sub.leak_sup_le ..).trans ?_
  rw [HX.Obj.Sub.leak_self,add_zero]
  exact le_rfl


variable {g : ∀ p, X' p ⟶ₕ Y' p}

theorem sum_defect (h : a.Arrow b f g) (U T) (S : Finset (FinPlace K)) (r : FinPlace K → ℝ) :
    G.ofReal (∑ v ∈ S, wt v * F.defect J (s.cold.map z.cold f) (s.sends z v (g (std v.1)))
      (s.cold.cut U) (z.cold.cut T) (r v)) ≤ₐ[2] a.rebate b f U T := by
  obtain ⟨N,k⟩ := V.le_sum_leak S
    (fun p => b.red (std p) (f.pass U T))
    (fun p => (g (std p)).pass (a.red (std p) U) (b.red (std p) T))
    (fun v _ => s.defect z unit weight v (h.spec (V.has v.1)) U T (r v))
  apply k.trans
  simp_rw [← (h.spec (V.has _)).refund_eq U T]
  exact AlmostLE.of_le <| sum_le_sumOn (a.legal_refund_p b f U T) std_injective N
    (fun p _ => d.pays p) (fun _ _ => a.refund_nonneg ..)


set_option maxHeartbeats 4000000 in
theorem rebate [C.Compact] [D.Strict] (h : a.Arrow b f g)
    (u y) (S : Finset (FinPlace K)) (r : FinPlace K → ℝ) :
    s.deg u + z.deg y +
      ↑(∑ v ∈ S, wt v * F.defect J (s.cold.map z.cold f) (s.sends z v (g (std v.1))) u y (r v)) ≤
      s.deg (u ⊓ (s.cold.map z.cold f).comap y) +
        z.deg ((s.cold.map z.cold f).map u ⊔ y) := by
  apply le_trans (s.two z f u y _ 0 ?_)
  · rw [WithBot.coe_zero,add_zero]
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 qi5 _
     have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q8 := @sends G κ C κH H t R _ _ qi2 qi3 V D hotStage M d X Y X' Y' a b F J s z
     have q19 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q20 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q19 }
     have q22 := fun (q18 : Tropic.Good q20 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q20 2) (Tropic.Step.of_zero _ _ true q18)
     let q23 := Tropic.Step.one q20
     have q24 := Tropic.Step.cmp_link q20 (Scale.v G) 2 q23 (@Scale.R.mod G 2) q22
     let q25 := Scale.v t.r
     let q26 := Tropic.Step.cost q20 2
     let q30 := Tropic.Step.two q20
     have q33 := fun (q31 : Tropic.Good q20 false false q26) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q31)
     have q48 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q20 2)
     have q111 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q20))
     have q217 : (∀ {q1 : Obj.Sub X} {q2 : Obj.Sub Y}, Cold.Link.cut s.cold q1 = u → Cold.Link.cut z.cold q2 = y → Grow 2 (Curve.Bundle.d a q1) 1 → Grow 2 (Curve.Bundle.d b q2) 1 → AlmostLE 2
       (Curve.Bundle.d a q1 + Curve.Bundle.d b q2 + Scale.ofReal G (∑ v ∈ S, wt v * Contour.defect F J (Cold.Link.map s.cold z.cold f) (q8 v (g (std v.fst))) u y (r v))) (Curve.Bundle.d a (Hom.stop f q1 q2) + Curve.Bundle.d b
       (Hom.pass f q1 q2) + Scale.ofReal G 0)) := fun {q1 : Obj.Sub X} {q2 : Obj.Sub Y} (q3 : Cold.Link.cut s.cold q1 = u) => let q9 := (Scale.ofReal G (∑ v ∈ S, wt v * Contour.defect F J (Cold.Link.map s.cold z.cold f) (q8 v (g
       (std v.fst))) (Cold.Link.cut s.cold q1) (Cold.Link.cut z.cold q2) (r v)) :); let q10 := (Curve.Bundle.d a q1 + Curve.Bundle.d b q2 + q9 :); let q11 := (Curve.Bundle.d a (Hom.stop f q1 q2) + Curve.Bundle.d b (Hom.pass f q1 q2) :);
       have q12 := (@congrArg _ Prop _ _ (fun _a => AlmostLE 2 q10 (q11 + _a)) (St.cast_zero G) :); have q13 := (@add_zero (Scale.R G) Scale.instFieldR.toDivisionRing.toAddGroupWithOne.toAddZeroClass q11 :);
       have q14 := (@congrArg _ Prop _ _ (fun _a => AlmostLE 2 q10 _a) q13 :); let q17 := (Scale.R.val (Curve.Bundle.d a q1) :); have q27 := (Tropic.spot_intro q20
       ({ base := 7, env := Tropic.fork q20 1 (Tropic.fork q20 0 (fun h => q26) fun h => q23) (Tropic.fork q20 2 (fun h => 2) fun h => q17) }) 1 q23 7 rfl rfl :); have q28 := (Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q27) :);
       have q35 := (Tropic.Mag.ofUnit q20 ({ base := 7, env := Tropic.fork q20 1 (Tropic.fork q20 0 (fun h => q26) fun h => q23) (Tropic.fork q20 2 (fun h => 2) fun h => q17) }) q25 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 7 1))) q28 :); have q37 := (Tropic.spot_intro q20 ({ base := 7, env := Tropic.fork q20 1 (Tropic.fork q20 0 (fun h => q26) fun h => q23) (Tropic.fork q20 2 (fun h => 2) fun h => q17) }) 3 q17 7 rfl rfl :);
       have q42 := (Tropic.spot_intro q20 ({ base := 7, env := Tropic.fork q20 1 (Tropic.fork q20 0 (fun h => q26) fun h => q23) (Tropic.fork q20 2 (fun h => 2) fun h => q17) }) 0 q26 7 rfl rfl :); have q43 := (Tropic.spot_intro q20
       ({ base := 7, env := Tropic.fork q20 1 (Tropic.fork q20 0 (fun h => q26) fun h => q23) (Tropic.fork q20 2 (fun h => 2) fun h => q17) }) 2 2 7 rfl rfl :); have q46 := (Tropic.Lin.ofZero _ _ true 2 _ (@Tropic.Lin.rzNeg q20 _ _
       (@Tropic.Lin.rscale q20 _ _ _ q43 q23 _ q27 1 2 (Tropic.Op.castRow q20 2))) :); have q50 := (fun (q45 : ¬Tropic.Cmp q20 q30 2 q23) => have q47 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))
       (Tropic.Lin.ofSmall _ _ true _ true _ _ q27 q45) 2 :); (Tropic.Lin.finish _ _ _ _ true _ q43 _ (Tropic.Lin.plus _ _ _ _ _ q46 _ q47) 0 (@Tropic.checked q20 _ _ 7 rfl rfl) q48 :) :);
       have q51 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ q27 (Classical.byContradiction q50) q22 (Tropic.Mag.twoMark q20 q25) :); have q55 := (Tropic.checked q20
       ({ base := 7, env := Tropic.fork q20 1 (Tropic.fork q20 0 (fun h => q26) fun h => q23) (Tropic.fork q20 2 (fun h => 2) fun h => q17) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl :); let q59 := (Scale.R.val (Curve.Bundle.d b q2) :);
       have q60 := (Tropic.spot_intro q20 ({ base := 7, env := Tropic.fork q20 1 (Tropic.fork q20 0 (fun h => q26) fun h => q23) (Tropic.fork q20 2 (fun h => 2) fun h => q59) }) 1 q23 7 rfl rfl :); have q61 := (Tropic.Mag.negUnit _ _ _
       (Tropic.Mag.ofOne _ _ _ q60) :); have q63 := (Tropic.spot_intro q20 ({ base := 7, env := Tropic.fork q20 1 (Tropic.fork q20 0 (fun h => q26) fun h => q23) (Tropic.fork q20 2 (fun h => 2) fun h => q59) }) 0 q26 7 rfl rfl :);
       have q65 := (Tropic.Mag.ofUnit q20 ({ base := 7, env := Tropic.fork q20 1 (Tropic.fork q20 0 (fun h => q26) fun h => q23) (Tropic.fork q20 2 (fun h => 2) fun h => q59) }) q25 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 7 1))) q61 :); have q66 := (Tropic.checked q20 ({ base := 7, env := Tropic.fork q20 1 (Tropic.fork q20 0 (fun h => q26) fun h => q23) (Tropic.fork q20 2 (fun h => 2) fun h => q59) }) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))))) 7 rfl rfl :);
       have q68 := (Tropic.spot_intro q20 ({ base := 7, env := Tropic.fork q20 1 (Tropic.fork q20 0 (fun h => q26) fun h => q23) (Tropic.fork q20 2 (fun h => 2) fun h => q59) }) 3 q59 7 rfl rfl :); have q73 := (Tropic.spot_intro q20
       ({ base := 7, env := Tropic.fork q20 1 (Tropic.fork q20 0 (fun h => q26) fun h => q23) (Tropic.fork q20 2 (fun h => 2) fun h => q59) }) 2 2 7 rfl rfl :); have q76 := (Tropic.Lin.ofZero _ _ true 2 _ (@Tropic.Lin.rzNeg q20 _ _
       (@Tropic.Lin.rscale q20 _ _ _ q73 q23 _ q60 1 2 (Tropic.Op.castRow q20 2))) :); have q79 := (fun (q75 : ¬Tropic.Cmp q20 q30 2 q23) => have q77 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))
       (Tropic.Lin.ofSmall _ _ true _ true _ _ q60 q75) 2 :); (Tropic.Lin.finish _ _ _ _ true _ q73 _ (Tropic.Lin.plus _ _ _ _ _ q76 _ q77) 0 (@Tropic.checked q20 _ _ 7 rfl rfl) q48 :) :);
       have q80 := (Tropic.Mag.weak _ _ _ _ _ _ q73 _ _ q60 (Classical.byContradiction q79) q22 (Tropic.Mag.twoMark q20 q25) :); let q87 := (max (q17 + q59 + Scale.R.val (Curve.Bundle.rebate a b f q1 q2) - (Scale.R.val (Curve.Bundle.d a
       (Hom.stop f q1 q2)) + Scale.R.val (Curve.Bundle.d b (Hom.pass f q1 q2)))) 0 :); let q90 := (q10 - q11 :); let q91 := (@max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q90) (@Scale.R.val G 0) :); let q92 := (Tropic.Op.sub q20 q91
       (Tropic.Step.zero q20) :); let q93 := (Scale.R.val q10 - Scale.R.val q11 :); let q94 := (Tropic.Op.sub q20 q91 q93 :); let q95 := (Scale.R.val q9 - Scale.R.val (Curve.Bundle.rebate a b f q1 q2) :); let q96 := (@max (NSA.Obj.El
       (fixed ℝ)) _ (Scale.R.val (q9 - Curve.Bundle.rebate a b f q1 q2)) (@Scale.R.val G 0) :);
       let q97 : (Tropic.Basis q20) := (({ base := 31, env := Tropic.fork q20 9 (Tropic.fork q20 4 (Tropic.fork q20 1 (Tropic.fork q20 0 (fun h => q26) fun h => q23) (Tropic.fork q20 2 (fun h => 2) (Tropic.fork q20 3 (fun h => q87) fun h =>
                                             q91))) (Tropic.fork q20 6 (Tropic.fork q20 5 (fun h => q93) fun h => q92) (Tropic.fork q20 7 (fun h => q17 + q59) (Tropic.fork q20 8 (fun h => std (∑ v ∈ S, wt v * Contour.defect F J
                                             (Cold.Link.map s.cold z.cold f) (q8 v (g (std v.fst))) (Cold.Link.cut s.cold q1) (Cold.Link.cut z.cold q2) (r v))) fun h => Scale.R.val
                                             (Curve.Bundle.d a q1 + Curve.Bundle.d b q2) + Scale.R.val q9)))) (Tropic.fork q20 14 (Tropic.fork q20 11 (Tropic.fork q20 10 (fun h => Scale.R.val (Curve.Bundle.d a
       (Hom.stop f q1 q2)) + Scale.R.val (Curve.Bundle.d b (Hom.pass f q1 q2))) fun h => q94) (Tropic.fork q20 12 (fun h => Tropic.Step.zero q20) (Tropic.fork q20 13 (fun h => q95) fun h => Scale.R.val (Curve.Bundle.rebate a b f q1 q2))))
       (Tropic.fork q20 16 (Tropic.fork q20 15 (fun h => q17 + q59 + Scale.R.val (Curve.Bundle.rebate a b f q1 q2)) fun h => q17 + q59 + Scale.R.val (Curve.Bundle.rebate a b f q1 q2) - (Scale.R.val (Curve.Bundle.d a
       (Hom.stop f q1 q2)) + Scale.R.val (Curve.Bundle.d b (Hom.pass f q1 q2)))) (Tropic.fork q20 17 (fun h => Tropic.Op.sub q20 q87 (q17 + q59 + Scale.R.val (Curve.Bundle.rebate a b f q1 q2) - (Scale.R.val (Curve.Bundle.d a
       (Hom.stop f q1 q2)) + Scale.R.val (Curve.Bundle.d b (Hom.pass f q1 q2))))) (Tropic.fork q20 18 (fun h => Tropic.Op.sub q20 q96 q95) fun h => q96)))) } : (Tropic.Basis q20)) :); have q98 := (Tropic.spot_intro q20 q97 7
       (q17 + q59) 31 rfl rfl :); have q99 := (Tropic.spot_intro q20 q97 8 (std (∑ v ∈ S, wt v * Contour.defect F J (Cold.Link.map s.cold z.cold f) (q8 v (g (std v.fst))) (Cold.Link.cut s.cold q1) (Cold.Link.cut z.cold q2)
       (r v))) 31 rfl rfl :); have q100 := (Tropic.spot_intro q20 q97 9 (Scale.R.val (Curve.Bundle.d a q1 + Curve.Bundle.d b q2) + Scale.R.val q9) 31 rfl rfl :); have q101 := (@Eq.refl (Hy ℝ) (Scale.R.val
       (Curve.Bundle.d a q1 + Curve.Bundle.d b q2) + Scale.R.val q9) :); have q102 := (Tropic.Lin.radd _ _ _ _ q98 _ _ q99 _ _ q100 q101 :); have q103 := (Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q20 q97 q93 _
       (@Tropic.spot_intro q20 q97 5 q93 31 rfl rfl) _ _ (@Tropic.spot_intro q20 q97 10 _ 31 rfl rfl) _ _ q100 (@Tropic.Op.subRow q20 _ _)) :); have q104 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q20 q97 11 q94 31 rfl rfl) _ _
       (Tropic.spot_intro q20 q97 5 q93 31 rfl rfl) _ _ (Tropic.spot_intro q20 q97 4 q91 31 rfl rfl) (Tropic.Op.subRow q20 q91 q93) :); have q105 := (Tropic.Lin.rzPlus _ _ _ q104 _ (@Tropic.Lin.rzNeg q20 q97 _
       (@Tropic.Lin.radd q20 q97 q92 _ (@Tropic.spot_intro q20 q97 6 q92 31 rfl rfl) _ _ (@Tropic.spot_intro q20 q97 12 _ 31 rfl rfl) q91 _ (Tropic.spot_intro q20 q97 4 q91 31 rfl rfl) (@Tropic.Op.subRow q20 q91 _))) :);
       have q106 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q102 _ q103) _ q105 :); have q107 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q20 q97 q95 _ (@Tropic.spot_intro q20 q97 13 q95 31 rfl rfl) _ _
       (@Tropic.spot_intro q20 q97 14 _ 31 rfl rfl) _ _ q99 (@Tropic.Op.subRow q20 _ _)) _ (@Tropic.Lin.rzNeg q20 q97 _ (@Tropic.Lin.radd q20 q97 _ _ q98 _ _ (@Tropic.spot_intro q20 q97 14 _ 31 rfl rfl) _ _
       (@Tropic.spot_intro q20 q97 15 _ 31 rfl rfl) rfl)) :); have q108 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q20 q97 _ _ (@Tropic.spot_intro q20 q97 16 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q20 q97 10 _ 31 rfl rfl) _ _
       (@Tropic.spot_intro q20 q97 15 _ 31 rfl rfl) (@Tropic.Op.subRow q20 _ _)) _ (@Tropic.Lin.rzNeg q20 q97 _ (@Tropic.Lin.radd q20 q97 _ _ (@Tropic.spot_intro q20 q97 17 _ 31 rfl rfl) _ _
       (@Tropic.spot_intro q20 q97 16 _ 31 rfl rfl) q87 _ (@Tropic.spot_intro q20 q97 3 q87 31 rfl rfl) (@Tropic.Op.subRow q20 q87 _))) :); have q109 := (Tropic.Lin.rzPlus _ _ _ q106 _ (Tropic.Lin.rzPlus _ _ _ q107 _ q108) :);
       have q110 := (Tropic.spot_intro q20 q97 12 (Tropic.Step.zero q20) 31 rfl rfl :); have q113 := (Tropic.Lin.ofZero _ _ false q91 _ (@Tropic.Lin.rzNeg q20 q97 _ (@Tropic.Lin.radd q20 q97 q92 _
       (@Tropic.spot_intro q20 q97 6 q92 31 rfl rfl) _ _ q110 q91 _ (Tropic.spot_intro q20 q97 4 q91 31 rfl rfl) (@Tropic.Op.subRow q20 q91 _))) :); have q114 := (Tropic.Lin.ofGood _ _ false q91 false _ _ q110 rfl :);
       have q130 := (@sum_defect _ _ _ _ _ _ _ _ _ qi2 _ _ V D _ _ d _ _ _ _ _ _ F J s z _ qi4 unit weight _ h q1 q2 S r :); have q132 := (fun (q129 : Tropic.Cmp q20 2 q23 q96) => Iff.mp (@Iff.refl _) q130 (@Iff.mpr _ _
       (@RTrop.grow G _ _ _) q129) :); have q134 := (Tropic.Lin.ofZero _ _ true q95 _ (@Tropic.Lin.rzNeg q20 q97 _ (@Tropic.Lin.radd q20 q97 _ _ (@Tropic.spot_intro q20 q97 18 _ 31 rfl rfl) q95 _
       (Tropic.spot_intro q20 q97 13 q95 31 rfl rfl) q96 _ (Tropic.spot_intro q20 q97 19 q96 31 rfl rfl) (@Tropic.Op.subRow q20 q96 q95))) :); have q136 := (Tropic.Lin.ofGood _ _ true q95 false _ _
       (@Tropic.spot_intro q20 q97 18 _ 31 rfl rfl) (Tropic.Op.maxX q20 q95 (Tropic.Step.zero q20)) :); have q158 := (Tropic.Lin.ofZero _ _ false q93 _ (@Tropic.Lin.rzPlus q20 q97 _ (@Tropic.Lin.rzNeg q20 q97 _ q104) _
       (@Tropic.Lin.radd q20 q97 q92 _ (Tropic.spot_intro q20 q97 6 q92 31 rfl rfl) _ _ q110 q91 _ (Tropic.spot_intro q20 q97 4 q91 31 rfl rfl) (@Tropic.Op.subRow q20 q91 _))) :);
       have q159 := (Tropic.Lin.ofGood _ _ false q93 true _ _ q110 rfl :); have q160 := (Tropic.Lin.plus _ _ _ _ _ q158 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) q159 :); have q177 := (Tropic.Lin.ofGood _ _ true q92 false _ _
       (@Tropic.spot_intro q20 q97 17 _ 31 rfl rfl) (@Tropic.Op.maxX q20 _ _) :); have q189 := (Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q20 q97 1 q23 31 rfl rfl) :); have q190 := (Tropic.Mag.ofUnit _ _ q25 _
       (Tropic.Mag.negUnit _ _ _ q189) :); have q203 := (fun (q198 : ¬Tropic.Cmp q20 q30 2 q23) => have q199 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q97 1 q23 31 rfl rfl) q198 :);
       have q200 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))) q199 2 :); have q201 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q20 q97 _ _ _ (@Tropic.Lin.rzNeg q20 q97 _
       (@Tropic.Lin.rscale q20 q97 _ _ (Tropic.spot_intro q20 q97 2 2 31 rfl rfl) q23 _ (Tropic.spot_intro q20 q97 1 q23 31 rfl rfl) 1 2 (Tropic.Op.castRow q20 2)))) _ q200 :); (Tropic.Lin.finish q20 q97 true 2 true (Tropic.Pack.spot
       (Nat.pow 31 2)) (Tropic.spot_intro q20 q97 2 2 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 31 1)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))) 2)) q201 0 (@Tropic.checked q20 q97 _ 31 rfl rfl) q48 :) :); have q204 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q20 q97 2 2 31 rfl rfl) _ _ (Tropic.spot_intro q20 q97 1 q23 31 rfl rfl) (Classical.byContradiction q203) q22 (Tropic.Mag.twoMark q20 q25) :); have q209 := (Tropic.checked q20 q97 (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))))) 31 rfl rfl :); have q213 := (fun (q5 : Grow 2 (Curve.Bundle.d a q1) 1) (q7 : Grow 2
       (Curve.Bundle.d b q2) 1) => have q38 := (@Iff.mp _ (Tropic.Cmp q20 2 q17 q23) (@RTrop.grow G 2 (Curve.Bundle.d a q1) 1) q5 :); have q57 := (fun (q16 : ¬Scale.Mod t.r q17) => have q41 := (fun (q29 : Tropic.Cmp q20 q30 q26 q23) =>
       have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q20 _ 0 q26 7 rfl rfl) _ _ q27 q29 q33 (Tropic.Mag.twoMark q20 q25) :); have q36 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q20 _ 0 q26 7 rfl rfl) _
       (Tropic.Mag.plus _ _ _ _ q35 _ q34) (@Tropic.checked q20 _ _ 7 rfl rfl) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ q27 q38 (Tropic.Step.cmp_z q20 q25 q17 q23 q16) q36 :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _
       (@Tropic.spot_intro q20 _ 3 q17 7 rfl rfl) q16 q24 _ q39 (@Tropic.checked q20 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q40 :) :); have q44 := (Tropic.Mag.weak _ _ _ q30 _ _ q42 _ _ q43 (Tropic.Step.cost_ub _ _ q41) q33
       (Tropic.Mag.twoMark q20 q25) :); have q52 := (Tropic.Mag.plus _ _ _ _ q44 _ q51 :); have q53 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q20 _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q35 _ q52)
       (@Tropic.checked q20 _ _ 7 rfl rfl) :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ q27 q38 (Tropic.Step.cmp_z q20 q25 q17 q23 q16) q53 :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q37 q16 q24 _ q54 q55 :);
       (Tropic.Mag.finish _ _ q56 :) :); have q69 := (@Iff.mp _ (Tropic.Cmp q20 2 q59 q23) (@RTrop.grow G 2 (Curve.Bundle.d b q2) 1) q7 :); have q85 := (fun (q58 : ¬Scale.Mod t.r q59) => have q72 := (fun
       (q62 : Tropic.Cmp q20 q30 q26 q23) => have q64 := (Tropic.Mag.weak _ _ _ _ _ _ q63 _ _ q60 q62 q33 (Tropic.Mag.twoMark q20 q25) :); have q67 := (Tropic.Mag.forceMark _ _ _ _ _ q63 _ (Tropic.Mag.plus _ _ _ _ q65 _ q64) q66 :);
       have q70 := (Tropic.Mag.weak _ _ _ _ _ _ q68 _ _ q60 q69 (Tropic.Step.cmp_z q20 q25 q59 q23 q58) q67 :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ (@Tropic.spot_intro q20 _ 3 q59 7 rfl rfl) q58 q24 _ q70
       (@Tropic.checked q20 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q71 :) :); have q74 := (Tropic.Mag.weak _ _ _ q30 _ _ q63 _ _ q73 (Tropic.Step.cost_ub _ _ q72) q33 (Tropic.Mag.twoMark q20 q25) :);
       have q81 := (Tropic.Mag.plus _ _ _ _ q74 _ q80 :); have q82 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q20 _ 0 q26 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q65 _ q81) (@Tropic.checked q20 _ _ 7 rfl rfl) :);
       have q83 := (Tropic.Mag.weak _ _ _ _ _ _ q68 _ _ q60 q69 (Tropic.Step.cmp_z q20 q25 q59 q23 q58) q82 :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q20 _ 1 q23 7 rfl rfl) _ _
       (@Tropic.spot_intro q20 _ 3 q59 7 rfl rfl) q58 q24 _ q83 (@Tropic.checked q20 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q84 :) :); have q86 := (@Curve.Bundle.Arrow.grade_rebate _ _ _ _ _ _ _ _ _ _ _ _ _ qi5 qi4 _ _ h _ _
       (Classical.byContradiction q57) (Classical.byContradiction q85) :); have q88 := (@Iff.mp _ (¬Tropic.Cmp q20 q25 q23 q87) (@Iff.refl _) q86 :); have q211 := (fun (q15 : ¬AlmostLE 2 q10 q11) => have q119 := (fun (q118 : ¬Grow 2 1
       (max q90 0)) => q15 (@Iff.mpr _ _ (@Iff.refl _) q118) :); have q120 := (@Iff.mp _ (Tropic.Cmp q20 2 q23 q91) (@RTrop.grow G _ _ _) (Classical.byContradiction q119) :); have q121 := (Tropic.Step.cmp_link _ _ _ _ q120
       (Tropic.Step.cmp_z _ _ _ _ q88) :); have q123 := (fun (q112 : ¬Tropic.Good q20 false false q94) => have q115 := (Tropic.Op.maxComp q20 q93 (Tropic.Step.zero q20) q112 :); have q116 := (Tropic.Lin.ofGood _ _ false q91 false _ _
       (Tropic.spot_intro q20 q97 6 q92 31 rfl rfl) q115 :); have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 12)) q114 (Tropic.Pack.spot (Nat.pow 31 6)) q116 :); (Tropic.Lin.finish q20 q97 false q91 false
       (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro q20 q97 4 q91 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 12)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Lin.plus _ _ _ _ _ q113 _ q117) 0
       (@Tropic.checked q20 q97 _ 31 rfl rfl) q121 :) :); have q124 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q123) :); have q125 := (Tropic.Lin.ofGood _ _ _ q92 _ _ _ (Tropic.spot_intro q20 q97 11 q94 31 rfl rfl) q124 :);
       have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Lin.ofGood _ _ _ q92 _ _ _ q110 q111) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))) q125 :); have q127 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q92 _ q109) _ q126 :); have q143 := (fun (q141 : Tropic.Good q20 false false q92) => Tropic.Lin.finish q20 q97 false q91 false (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro q20 q97 4 q91 31 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 6)))) (@Tropic.Lin.plus q20 q97 _ q91 _ q113 _ (@Tropic.Lin.plus q20 q97 _ q91 _ q114 _ (@Tropic.Lin.ofGood q20 q97 _ q91 _ q92 _ (Tropic.spot_intro q20 q97 6 q92 31 rfl rfl) q141))) 0
       (@Tropic.checked q20 q97 _ 31 rfl rfl) q121 :); have q145 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q97 1 q23 31 rfl rfl) _ _ (Tropic.spot_intro q20 q97 4 q91 31 rfl rfl) q120 (Tropic.Step.cmp_z _ _ _ _ q88)
       (Tropic.Mag.rootMark q20 2) :); have q150 := (fun (q148 : Tropic.Cmp q20 q30 q91 q94) => Tropic.Step.cmp_link _ _ _ _ q148 q121 (Classical.byContradiction q123) :); have q151 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q20 q97 11 q94 31 rfl rfl) q150 :); have q155 := (fun (q146 : ¬Tropic.Cmp q20 q30 q91 q93) => have q147 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q20 q97 5 q93 31 rfl rfl) q146 :);
       have q152 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 5)) q147 (Tropic.Pack.spot (Nat.pow 31 11)) q151 :); have q153 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q20 q97 _ q91 _
       (@Tropic.Lin.rzNeg q20 q97 _ q104)) _ q152 :); (Tropic.Lin.finish q20 q97 false q91 false (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro q20 q97 4 q91 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot
       (Nat.pow 31 11)))) q153 0 (@Tropic.checked q20 q97 _ 31 rfl rfl) q121 :) :); have q156 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q97 4 q91 31 rfl rfl) _ _ (Tropic.spot_intro q20 q97 5 q93 31 rfl rfl)
       (Classical.byContradiction q155) q121 (Tropic.Mag.twoMark q20 2) :); have q162 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q155) q121 :); have q164 := (fun (q161 : Tropic.Cmp q20 q30 q93 q94) =>
       Tropic.Step.cmp_link _ _ _ _ q161 q162 (Classical.byContradiction q123) :); have q165 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q20 q97 11 q94 31 rfl rfl) q164 :); have q169 := (fun
       (q157 : ¬Tropic.Cmp q20 q30 q93 q92) => have q166 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q20 q97 6 q92 31 rfl rfl) q157 :); have q167 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 11)) q165
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) q166 :); (Tropic.Lin.finish q20 q97 false q93 true (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.spot_intro q20 q97 5 q93 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Lin.plus _ _ _ _ _ q160 _ q167) 0 (@Tropic.checked q20 q97 _ 31 rfl rfl) q162 :) :); have q170 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q20 q97 5 q93 31 rfl rfl) _ _ (Tropic.spot_intro q20 q97 6 q92 31 rfl rfl) (Classical.byContradiction q169) q162 (Tropic.Mag.twoMark q20 2) :); have q174 := (fun (q128 : Tropic.Promo q20 true q92 q95) =>
       have q139 := (fun (q133 : ¬Tropic.Promo q20 true q95 q96) => have q135 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q97 19 q96 31 rfl rfl) q133 :); have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 19))) q135 (Tropic.Pack.spot (Nat.pow 31 18)) q136 :); (Tropic.Lin.finish q20 q97 true q95 true (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.spot_intro q20 q97 13 q95 31 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 19))) (Tropic.Pack.spot (Nat.pow 31 18)))) (Tropic.Lin.plus _ _ _ _ _ q134 _ q137) 0 (@Tropic.checked q20 q97 _ 31 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q128) :) :);
       have q140 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q139) :); have q144 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q128) q143 :); have q171 := (Tropic.Mag.plus _ _ _ _ q170 _
       (@Tropic.Mag.plus q20 q97 _ _ (@Tropic.Mag.weak q20 q97 _ q30 q92 _ (Tropic.spot_intro q20 q97 6 q92 31 rfl rfl) q95 _ (Tropic.spot_intro q20 q97 13 q95 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q128) q143
       (Tropic.Mag.twoMark q20 2)) _ (@Tropic.Mag.weak q20 q97 _ q30 q95 _ (Tropic.spot_intro q20 q97 13 q95 31 rfl rfl) q96 _ (Tropic.spot_intro q20 q97 19 q96 31 rfl rfl) q140 q144 (Tropic.Mag.twoMark q20 2))) :);
       have q172 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q145 _ q156) _ q171 :); have q173 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q97 19 q96 31 rfl rfl) _ _ (Tropic.spot_intro q20 q97 1 q23 31 rfl rfl) q132
       (Tropic.Step.cmp_link _ q30 _ _ q140 q144) _ q172 (@Tropic.checked q20 q97 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q173 :) :); have q175 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q97 13 q95 31 rfl rfl) q174 :);
       have q185 := (fun (q180 : Tropic.Good q20 true true q92) => have q181 := (Tropic.Step.sign_zero _ q92 (Tropic.Op.maxY q20 q93 (Tropic.Step.zero q20)) q180 :); have q182 := (Tropic.Lin.ofGood _ _ false q91 false _ _
       (Tropic.spot_intro q20 q97 6 q92 31 rfl rfl) q181 :); have q183 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 12)) q114 (Tropic.Pack.spot (Nat.pow 31 6)) q182 :); (Tropic.Lin.finish q20 q97 false q91 false
       (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro q20 q97 4 q91 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 12)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Lin.plus _ _ _ _ _ q113 _ q183) 0
       (@Tropic.checked q20 q97 _ 31 rfl rfl) q121 :) :); have q187 := (fun (q89 : ¬Tropic.Promo q20 true q92 q87) => have q176 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q97 3 q87 31 rfl rfl) q89 :);
       have q178 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) q176 (Tropic.Pack.spot (Nat.pow 31 17)) q177 :); have q179 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 13))) q175 _ q178 :); (Tropic.Lin.finish q20 q97 true q92 true (Tropic.Pack.spot (Nat.pow 31 6)) (@Tropic.spot_intro q20 _ 6 q92 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot
       (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 17))
       (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.spot (Nat.pow 31 17))))) (Tropic.Lin.plus _ _ _ _ _ q127 _ q179) 0
       (@Tropic.checked q20 q97 _ 31 rfl rfl) q185 :) :); have q188 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q187) :); have q193 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q97 4 q91 31 rfl rfl) _ _
       (Tropic.spot_intro q20 q97 5 q93 31 rfl rfl) (Classical.byContradiction q155) q121 (Tropic.Mag.twoMark q20 q25) :); have q196 := (fun (q191 : Tropic.Cmp q20 q30 q26 q23) => have q192 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q20 q97 1 q23 31 rfl rfl) _ _ (Tropic.spot_intro q20 q97 4 q91 31 rfl rfl) q120 (Tropic.Step.cmp_z _ _ _ _ q88) (@Tropic.Mag.forceMark q20 q97 q25 _ _ (Tropic.spot_intro q20 q97 0 q26 31 rfl rfl) _
       (@Tropic.Mag.plus q20 q97 q25 _ q190 _ (@Tropic.Mag.weak q20 q97 q25 q30 q26 _ (Tropic.spot_intro q20 q97 0 q26 31 rfl rfl) q23 _ (Tropic.spot_intro q20 q97 1 q23 31 rfl rfl) q191 q33 (Tropic.Mag.twoMark q20 q25)))
       (@Tropic.checked q20 q97 _ 31 rfl rfl)) :); have q194 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q192 _ q193) _ (@Tropic.Mag.plus q20 q97 q25 _ (@Tropic.Mag.weak q20 q97 q25 q30 q93 _
       (Tropic.spot_intro q20 q97 5 q93 31 rfl rfl) q92 _ (Tropic.spot_intro q20 q97 6 q92 31 rfl rfl) (Classical.byContradiction q169) q162 (Tropic.Mag.twoMark q20 q25)) _ (@Tropic.Mag.weak q20 q97 q25 q30 q92 _
       (Tropic.spot_intro q20 q97 6 q92 31 rfl rfl) q87 _ (Tropic.spot_intro q20 q97 3 q87 31 rfl rfl) q188 q143 (Tropic.Mag.twoMark q20 q25))) :); have q195 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q20 q97 3 q87 31 rfl rfl) _ _ (Tropic.spot_intro q20 q97 1 q23 31 rfl rfl) q88 (Tropic.Step.cmp_link _ q30 _ _ q188 q143) _ q194 (@Tropic.checked q20 q97 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q195 :) :);
       have q197 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q20 q97 0 q26 31 rfl rfl) _ _ (Tropic.spot_intro q20 q97 2 2 31 rfl rfl) (Tropic.Step.cost_ub _ _ q196) q33 (Tropic.Mag.twoMark q20 q25) :);
       have q205 := (Tropic.Mag.plus _ _ _ _ q190 _ (Tropic.Mag.plus _ _ _ _ q197 _ q204) :); have q206 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q20 q97 0 q26 31 rfl rfl) _ q205 (@Tropic.checked q20 q97 _ 31 rfl rfl) :);
       have q207 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q97 1 q23 31 rfl rfl) _ _ (Tropic.spot_intro q20 q97 4 q91 31 rfl rfl) q120 (Tropic.Step.cmp_z _ _ _ _ q88) q206 :); have q208 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q207 _ q193) _ (@Tropic.Mag.plus q20 q97 q25 _ (@Tropic.Mag.weak q20 q97 q25 q30 q93 _ (Tropic.spot_intro q20 q97 5 q93 31 rfl rfl) q92 _ (Tropic.spot_intro q20 q97 6 q92 31 rfl rfl)
       (Classical.byContradiction q169) q162 (Tropic.Mag.twoMark q20 q25)) _ (@Tropic.Mag.weak q20 q97 q25 q30 q92 _ (Tropic.spot_intro q20 q97 6 q92 31 rfl rfl) q87 _ (Tropic.spot_intro q20 q97 3 q87 31 rfl rfl) q188 q143
       (Tropic.Mag.twoMark q20 q25))) :); have q210 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q97 3 q87 31 rfl rfl) _ _ (Tropic.spot_intro q20 q97 1 q23 31 rfl rfl) q88
       (Tropic.Step.cmp_link _ q30 _ _ q188 q143) _ q208 q209 :); (Tropic.Mag.finish _ _ q210 :) :); have q212 := (Eq.mpr (_root_.id q14) (Classical.byContradiction q211) :); (Eq.mpr (_root_.id q12) q212 :) :); have q215 := (fun
       (q4 : Cold.Link.cut z.cold q2 = y) => @Eq.ndrec _ _ (fun y => Grow 2 (Curve.Bundle.d a q1) 1 → Grow 2 (Curve.Bundle.d b q2) 1 → AlmostLE 2 (Curve.Bundle.d a q1 + Curve.Bundle.d b q2 + Scale.ofReal G
       (∑ v ∈ S, wt v * Contour.defect F J (Cold.Link.map s.cold z.cold f) (q8 v (g (std v.fst))) (Cold.Link.cut s.cold q1) y (r v))) (q11 + Scale.ofReal G 0)) q213 _ q4 :);
       (@Eq.ndrec _ _ (fun u => Cold.Link.cut z.cold q2 = y → Grow 2 (Curve.Bundle.d a q1) 1 → Grow 2 (Curve.Bundle.d b q2) 1 → AlmostLE 2 (Curve.Bundle.d a q1 + Curve.Bundle.d b q2 + Scale.ofReal G (∑ v ∈ S, wt v * Contour.defect F J
          (Cold.Link.map s.cold z.cold f) (q8 v (g (std v.fst))) u y (r v))) (q11 + Scale.ofReal G 0)) q215 _ q3 :)
     exact @q217)

end OAI.NumberTheory.ShaFiniteness.RCPortal.Deck.Seed
