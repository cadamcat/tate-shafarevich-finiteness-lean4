-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Rich.Flag
public import OAI.NumberTheory.RankCircuits.Rich.Mask
public import OAI.NumberTheory.RankCircuits.Flags.Lift

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} [C.Wealth] {I : NSA.Obj.{3}}
variable {v : I → C.Obj} {x y : ∀ i, (v i).Flag}

variable {κ' : HX.Sig G} {D : HX G κ'} [D.Wealth] {w : I → D.Obj} {z : ∀ i, (w i).Flag}
    {f : ∀ i, (v i).Sub → (w i).Sub → G.R}

private theorem cross_repr (hx : Richly x) (hz : Richly z)
    (hf : ∀ (J : NSA.Obj.{3}) (r : J → I), IsInternal r → ∀ u y,
      Richly u → Richly y → Legal (fun j => f (r j) (u j) (y j))) :
    ∃ b, ∃ m : G.Mod b, (fun i => (x i).cross (z i) (f i)) =
      fun i => G.res (-b) * f i ⊤ ⊤ - G.res b * f i ⊥ ⊥ +
        reval (G.line (-b) b m.neg m) (fun t => f i ((x i).cut t) ((z i).cut t)) := by
  obtain ⟨a,m,_,h⟩ := rich_boxes hx
  obtain ⟨b,n,_,k⟩ := rich_boxes hz
  refine ⟨max a b,m.max n,funext fun i =>
    Within.cross ((h i).mono (le_max_left ..)) ((k i).mono (le_max_right ..))
      (by (set_option backward.isDefEq.respectTransparency false in
           rename_i qi1 _
           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
           let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
           let q4 := Tropic.Op.sub q3 (-max a b) (max a b)
           have q5 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max a b) a) (Tropic.fork q3 1 (fun h => a) fun h => max a b)) (Tropic.fork q3 3 (fun h => -max a b)
             (Tropic.fork q3 4 (fun h => Tropic.Step.zero q3) fun h => q4)) }) 0 (Tropic.Op.sub q3 (max a b) a) 19 rfl rfl
           have q6 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max a b) a) (Tropic.fork q3 1 (fun h => a) fun h => max a b)) (Tropic.fork q3 3 (fun h => -max a b)
             (Tropic.fork q3 4 (fun h => Tropic.Step.zero q3) fun h => q4)) }) 1 a 19 rfl rfl
           have q7 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max a b) a) (Tropic.fork q3 1 (fun h => a) fun h => max a b)) (Tropic.fork q3 3 (fun h => -max a b)
             (Tropic.fork q3 4 (fun h => Tropic.Step.zero q3) fun h => q4)) }) 2 (max a b) 19 rfl rfl
           have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 (max a b) a)
           have q9 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) 2
           have q10 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 19 rfl rfl) _ _ q7 _ _ (@Tropic.spot_intro q3 _ 4 _ 19 rfl rfl) (@Tropic.Op.negRow q3 _))) _
             (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 5 q4 19 rfl rfl) _ _ q7 _ _ (@Tropic.spot_intro q3 _ 3 _ 19 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
           have q11 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q9 _ q10)
           have q12 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
           have q13 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max a b) a) (Tropic.fork q3 1 (fun h => a) fun h => max a b)) (Tropic.fork q3 3 (fun h => -max a b)
             (Tropic.fork q3 4 (fun h => Tropic.Step.zero q3) fun h => q4)) }) 4 (Tropic.Step.zero q3) 19 rfl rfl
           have q14 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13 (Tropic.Step.of_zero _ _ true q12)
           have q15 := Tropic.Lin.plus _ _ _ _ _ q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q14
           have q16 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Lin.ofGood _ _ true q4 false _ _ q6 qi1) 2
           have q17 := Tropic.Lin.ofGood _ _ true q4 false _ _ q5 (Tropic.Op.maxX q3 a b)
           have q18 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) q17 2
           have q19 := Tropic.Lin.plus _ _ _ _ _ q15 _ (Tropic.Lin.plus _ _ _ _ _ q16 _ q18)
           have q23 := fun (q1 : ¬-max a b ≤ max a b) => have q21 := (fun (q20 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _) q20) :);
             (Tropic.Lin.finish q3 ({ base := 19, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max a b) a) (Tropic.fork q3 1 (fun h => a) fun h => max a b)) (Tropic.fork q3 3 (fun h => -max a b) (Tropic.fork q3 4
                (fun h => Tropic.Step.zero q3) fun h => q4)) }) true q4 true (Tropic.Pack.spot (Nat.pow 19 5)) (@Tropic.spot_intro _ _ 5 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.times
                (Tropic.Pack.spot (Nat.pow 19 1)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2))) q19 0 (@Tropic.checked q3 _ _ 19 rfl rfl) q21 :)
           exact Classical.byContradiction q23)) _ _ _ ?_⟩
  suffices p4h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Obj.Sub (v i)), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → Obj.Sub (w i)), Plot x_1 → Plot fun i_1 => f i (x i_1) (x_1 i_1) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => p4h J_1
    (fun j => x (ieval r j)) (Plot.reindex ‹Plot x› r) x_1 ‹Plot x_1›
  refine fun P u hu y hy => (?_ : Plot fun i_1 => f i (u i_1) (y i_1))
  exact plot_iff_legal.mpr (hf _ (fun _ => i) (by (set_option backward.isDefEq.respectTransparency false in
                                                   exact @isInternal_const P.obj I i)) u y (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                rename_i qi1 _ _ _
                                                                                                have q9 := fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El P.obj)
                                                                                                  (q5 : Plot q4) => @legal_auto _ _ _ (@Obj.instAllLegal G κ C) (v i) q2 :);
                                                                                                  (@plot_fun q1 (fun i => NSA.Obj.El P.obj) (fun i x => HX.Obj C) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1})
                                                                                                     (Space.prod.{2, 2} (@zoneSpace G κ C) (@zoneSpace G κ C))) (fun i => instLawElInternalSpaceDyn P.obj) (fun i x =>
                                                                                                     instLawProdInternalSpaceDynZoneSpace) (fun i_1 i_2 => v i) q7 :)
                                                                                                have q11 := @Legal.petit _ _ _ _ _ (Probe.test P) (fun (q10 : Probe) => Plot.asLegal hu q10)
                                                                                                exact @Sub.rich_petit _ _ _ qi1 _ _ _ (@Legal.petit _ _ _ _ _ (Probe.test P) q9) q11)) (by 
                                                                          (set_option backward.isDefEq.respectTransparency false in
                                                                           rename_i qi1 _ _
                                                                           have q9 := fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El P.obj) (q5 : Plot q4) =>
                                                                             @legal_auto _ _ _ (@Obj.instAllLegal G κ' D) (w i) q2 :);
                                                                             (@plot_fun q1 (fun i => NSA.Obj.El P.obj) (fun i x => HX.Obj D) (internalSpace Dyn) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1})
                                                                                (Space.prod.{2, 2} (@zoneSpace G κ' D) (@zoneSpace G κ' D))) (fun i => instLawElInternalSpaceDyn P.obj) (fun i x => instLawProdInternalSpaceDynZoneSpace)
                                                                                (fun i_1 i_2 => w i) q7 :)
                                                                           have q11 := @Legal.petit _ _ _ _ _ (Probe.test P) (fun (q10 : Probe) => Plot.asLegal hy q10)
                                                                           exact @Sub.rich_petit _ _ _ qi1 _ _ _ (@Legal.petit _ _ _ _ _ (Probe.test P) q9) q11)))

theorem reward_cross (hx : Richly x) (hz : Richly z)
    (hf : ∀ (J : NSA.Obj.{3}) (r : J → I), IsInternal r → ∀ u y,
      Richly u → Richly y → Reward (fun j => f (r j) (u j) (y j)))
    (hi : TwoWay (fun i => f i ⊤ ⊤)) (lo : TwoWay (fun i => f i ⊥ ⊥)) :
    Reward (fun i => (x i).cross (z i) (f i)) := by
  obtain ⟨_,_,e⟩ := cross_repr (f := f) hx hz
    (fun _ _ h _ _ k l => (hf _ _ h _ _ k l).legal)
  rw [e]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q1 := RichRules.mul_twoway_left (@Global.const G I (Scale.res G qi1)) lo
   have q2 := RichRules.mul_twoway_left (@Global.const G I (Scale.res G (-qi1))) hi
   have q3 := Reward.sub_penalty (TwoWay.reward q2) (TwoWay.penalty q1)
   have q5 := fun (q4 : NSA.Obj.El I) => Scale.instModMassLine (Scale.Mod.neg qi2) qi2
   have q7 := Scale.instSlimSupportLine (Scale.Mod.neg qi2) qi2
   have q16 := fun (q8 : Probe) => have q14 := (fun (q9 : Probe) (q10 : NSA.Obj.El (Arr q9.obj q8.obj)) (q11 : NSA.Obj.El q9.obj → NSA.Obj.El I) (q12 : Plot q11) => @legal_auto _ _ _ (NSA.instAllLegalEl (fixed Type))
     (GermKit.U.standard ℝ) q9 :); (@plot_fun q8 (fun i => NSA.Obj.El I) (fun i x => Obj) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i i_1 => instLawElInternalSpaceDyn (GermKit.U.standard Type))
                                      (fun i i_1 => fixed ℝ) q14 :)
   have q17 := Petit.of_knotted (@Knotted.const I Obj (fixed ℝ)) q16
   have q18 := Scale.Mod.neg qi2
   have q19 := @Knotted.const I (NSA.Obj.El (HMeasure (fixed ℝ))) (Scale.line G (-qi1) qi1 q18 qi2)
   have q28 := fun (q20 : Probe) => have q26 := (fun (q21 : Probe) (q22 : NSA.Obj.El (Arr q21.obj q20.obj)) (q23 : NSA.Obj.El q21.obj → NSA.Obj.El I) (q24 : Plot q23) => @legal_auto _ _ _ (NSA.instAllLegalEl (HMeasure (fixed ℝ)))
     (Scale.line G (-qi1) qi1 q18 qi2) q21 :); (@plot_fun q20 (fun i => NSA.Obj.El I) (fun i x => NSA.Obj.El (HMeasure (fixed ℝ))) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                  instLawElInternalSpaceDyn (HMeasure (fixed ℝ))) (fun i i_1 => Scale.line G (-qi1) qi1 q18 qi2) q26 :)
   have q35 := fun (q29 : Obj) (q30 : NSA.Obj.El q29 → NSA.Obj.El I) (q31 : IsInternal q30) (q32 : NSA.Obj.El q29 → NSA.Obj.El (fixed ℝ)) (q33 : Petit q32) => hf _ _ q31 _ _ (rich_cut_apply (Richly.pull hx _ q31) q33) (rich_cut_apply
     (Richly.pull hz _ q31) q33)
   have q36 := @Mask.reval_reward _ _ _ _ q5 (fun (q6 : NSA.Obj.El I) => q7) (fun i t => f i ((x i).cut t) ((z i).cut t)) q17 (Petit.of_knotted q19 q28) q35
   exact Reward.add q3 q36)

theorem penalty_cross (hx : Richly x) (hz : Richly z)
    (hf : ∀ (J : NSA.Obj.{3}) (r : J → I), IsInternal r → ∀ u y,
      Richly u → Richly y → Penalty (fun j => f (r j) (u j) (y j)))
    (hi : TwoWay (fun i => f i ⊤ ⊤)) (lo : TwoWay (fun i => f i ⊥ ⊥)) :
    Penalty (fun i => (x i).cross (z i) (f i)) := by
  obtain ⟨_,_,e⟩ := cross_repr (f := f) hx hz
    (fun _ _ h _ _ k l => (hf _ _ h _ _ k l).legal)
  rw [e]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q1 := RichRules.mul_twoway_left (@Global.const G I (Scale.res G qi1)) lo
   have q2 := RichRules.mul_twoway_left (@Global.const G I (Scale.res G (-qi1))) hi
   have q3 := Penalty.sub_reward (TwoWay.penalty q2) (TwoWay.reward q1)
   have q5 := fun (q4 : NSA.Obj.El I) => Scale.instModMassLine (Scale.Mod.neg qi2) qi2
   have q7 := Scale.instSlimSupportLine (Scale.Mod.neg qi2) qi2
   have q16 := fun (q8 : Probe) => have q14 := (fun (q9 : Probe) (q10 : NSA.Obj.El (Arr q9.obj q8.obj)) (q11 : NSA.Obj.El q9.obj → NSA.Obj.El I) (q12 : Plot q11) => @legal_auto _ _ _ (NSA.instAllLegalEl (fixed Type))
     (GermKit.U.standard ℝ) q9 :); (@plot_fun q8 (fun i => NSA.Obj.El I) (fun i x => Obj) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i i_1 => instLawElInternalSpaceDyn (GermKit.U.standard Type))
                                      (fun i i_1 => fixed ℝ) q14 :)
   have q17 := Petit.of_knotted (@Knotted.const I Obj (fixed ℝ)) q16
   have q18 := Scale.Mod.neg qi2
   have q19 := @Knotted.const I (NSA.Obj.El (HMeasure (fixed ℝ))) (Scale.line G (-qi1) qi1 q18 qi2)
   have q28 := fun (q20 : Probe) => have q26 := (fun (q21 : Probe) (q22 : NSA.Obj.El (Arr q21.obj q20.obj)) (q23 : NSA.Obj.El q21.obj → NSA.Obj.El I) (q24 : Plot q23) => @legal_auto _ _ _ (NSA.instAllLegalEl (HMeasure (fixed ℝ)))
     (Scale.line G (-qi1) qi1 q18 qi2) q21 :); (@plot_fun q20 (fun i => NSA.Obj.El I) (fun i x => NSA.Obj.El (HMeasure (fixed ℝ))) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                  instLawElInternalSpaceDyn (HMeasure (fixed ℝ))) (fun i i_1 => Scale.line G (-qi1) qi1 q18 qi2) q26 :)
   have q35 := fun (q29 : Obj) (q30 : NSA.Obj.El q29 → NSA.Obj.El I) (q31 : IsInternal q30) (q32 : NSA.Obj.El q29 → NSA.Obj.El (fixed ℝ)) (q33 : Petit q32) => hf _ _ q31 _ _ (rich_cut_apply (Richly.pull hx _ q31) q33) (rich_cut_apply
     (Richly.pull hz _ q31) q33)
   have q36 := @Mask.reval_penalty _ _ _ _ q5 (fun (q6 : NSA.Obj.El I) => q7) (fun i t => f i ((x i).cut t) ((z i).cut t)) q17 (Petit.of_knotted q19 q28) q35
   exact Penalty.add q3 q36)

theorem twoway_cross (hx : Richly x) (hz : Richly z)
    (hf : ∀ (J : NSA.Obj.{3}) (r : J → I), IsInternal r → ∀ u y,
      Richly u → Richly y → TwoWay (fun j => f (r j) (u j) (y j))) :
    TwoWay (fun i => (x i).cross (z i) (f i)) := by
  have hv := petit_ambient hx
  have hw := petit_ambient hz
  have hi : TwoWay (fun i => f i ⊤ ⊤) := hf _ (fun i => i) (by (set_option backward.isDefEq.respectTransparency false in
                                                                exact @IsInternal.id I)) _ _ (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                  rename_i qi1 _
                                                                                                  have q12 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : Obj.Sub (v q1) ≍ Obj.Sub (v q2)) (q4 : HEq (α := Top (Obj.Sub
                                                                                                    (v q1))) Sub.instTop (β := Top (Obj.Sub (v q2))) Sub.instTop) => have q10 := (fun (q5 : Top (Obj.Sub (v q1))) (q6 : Top (Obj.Sub (v q1)))
                                                                                                    (q7 : q5 ≍ q6) => have q8 := (@HEq.refl (Obj.Sub (v q1)) (@Top.top (Obj.Sub (v q1)) q5) :); (@Eq.ndrec (Top (Obj.Sub (v q1))) q5 (fun
                                                                                                    (self' : Top (Obj.Sub (v q1))) => @HEq (Obj.Sub (v q1)) (@Top.top (Obj.Sub (v q1)) q5) (Obj.Sub (v q1)) ⊤) q8 q6 (eq_of_heq q7) :) :);
                                                                                                    (@Eq.ndrec (Type 1) (Obj.Sub (v q1)) (fun (α' : Type 1) => ∀ (self : Top (Obj.Sub (v q1))) (self' : Top α'), self ≍ self' → HEq
                                                                                                       (α := Obj.Sub (v q1)) ⊤ (β := α') ⊤) q10 (Obj.Sub (v q2)) (eq_of_heq q3) Sub.instTop Sub.instTop q4 :)
                                                                                                  have q17 := fun (q13 : NSA.Obj.El I) (q14 : NSA.Obj.El I) (q15 : v q13 ≍ v q14) => @Eq.ndrec (HX.Obj C) (v q13) (fun X' => Obj.Sub
                                                                                                    (v q13) ≍ Obj.Sub X') (@HEq.refl (Type 1) (Obj.Sub (v q13))) (v q14) (eq_of_heq q15)
                                                                                                  have q18 := RichMeta.Knot.plug (OnKernel.all q17) (@Petit.knotted I _ _ _ v hv)
                                                                                                  have q23 := fun (q19 : NSA.Obj.El I) (q20 : NSA.Obj.El I) (q21 : v q19 ≍ v q20) => @Eq.ndrec (HX.Obj C) (v q19) (fun (X' : HX.Obj C) => HEq
                                                                                                    (α := Top (Obj.Sub (v q19))) Sub.instTop (β := Top (Obj.Sub X')) Sub.instTop) (@HEq.refl (Top (Obj.Sub (v q19))) Sub.instTop) (v q20)
                                                                                                    (eq_of_heq q21)
                                                                                                  have q24 := RichMeta.Knot.plug (OnKernel.all q23) (@Petit.knotted I _ _ _ v hv)
                                                                                                  have q25 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q12) q18) q24
                                                                                                  have q34 := fun (q26 : Probe) => have q32 := (fun (q27 : Probe) (q28 : NSA.Obj.El (Arr q27.obj q26.obj))
                                                                                                    (q29 : NSA.Obj.El q27.obj → NSA.Obj.El I) (q30 : Plot q29) => Plot.app (@Sub.legal_top G κ C q27) (Plot.app (Petit.legal hv q27) q30) :);
                                                                                                    (@plot_fun q26 (fun i => NSA.Obj.El I) (fun i x => Obj.Sub (v x)) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn I)
                                                                                                       (fun i x => Sub.instLawZoneSpace) (fun i i_1 => ⊤) q32 :)
                                                                                                  exact @Sub.rich_petit _ _ _ qi1 _ _ _ hv (Petit.of_knotted q25 q34))) (by 
                                                                                       (set_option backward.isDefEq.respectTransparency false in
                                                                                        rename_i qi1
                                                                                        have q12 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : Obj.Sub (w q1) ≍ Obj.Sub (w q2)) (q4 : HEq (α := Top (Obj.Sub (w q1))) Sub.instTop
                                                                                          (β := Top (Obj.Sub (w q2))) Sub.instTop) => have q10 := (fun (q5 : Top (Obj.Sub (w q1))) (q6 : Top (Obj.Sub (w q1))) (q7 : q5 ≍ q6) =>
                                                                                          have q8 := (@HEq.refl (Obj.Sub (w q1)) (@Top.top (Obj.Sub (w q1)) q5) :); (@Eq.ndrec (Top (Obj.Sub (w q1))) q5 (fun (self' : Top (Obj.Sub (w q1))) =>
                                                                                          @HEq (Obj.Sub (w q1)) (@Top.top (Obj.Sub (w q1)) q5) (Obj.Sub (w q1)) ⊤) q8 q6 (eq_of_heq q7) :) :);
                                                                                          (@Eq.ndrec (Type 1) (Obj.Sub (w q1)) (fun (α' : Type 1) => ∀ (self : Top (Obj.Sub (w q1))) (self' : Top α'), self ≍ self' → HEq (α := Obj.Sub
                                                                                             (w q1)) ⊤ (β := α') ⊤) q10 (Obj.Sub (w q2)) (eq_of_heq q3) Sub.instTop Sub.instTop q4 :)
                                                                                        have q17 := fun (q13 : NSA.Obj.El I) (q14 : NSA.Obj.El I) (q15 : w q13 ≍ w q14) => @Eq.ndrec (HX.Obj D) (w q13) (fun X' => Obj.Sub (w q13) ≍ Obj.Sub X')
                                                                                          (@HEq.refl (Type 1) (Obj.Sub (w q13))) (w q14) (eq_of_heq q15)
                                                                                        have q18 := RichMeta.Knot.plug (OnKernel.all q17) (@Petit.knotted I _ _ _ w hw)
                                                                                        have q23 := fun (q19 : NSA.Obj.El I) (q20 : NSA.Obj.El I) (q21 : w q19 ≍ w q20) => @Eq.ndrec (HX.Obj D) (w q19) (fun (X' : HX.Obj D) => HEq (α := Top
                                                                                          (Obj.Sub (w q19))) Sub.instTop (β := Top (Obj.Sub X')) Sub.instTop) (@HEq.refl (Top (Obj.Sub (w q19))) Sub.instTop) (w q20) (eq_of_heq q21)
                                                                                        have q24 := RichMeta.Knot.plug (OnKernel.all q23) (@Petit.knotted I _ _ _ w hw)
                                                                                        have q25 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q12) q18) q24
                                                                                        have q34 := fun (q26 : Probe) => have q32 := (fun (q27 : Probe) (q28 : NSA.Obj.El (Arr q27.obj q26.obj)) (q29 : NSA.Obj.El q27.obj → NSA.Obj.El I)
                                                                                          (q30 : Plot q29) => Plot.app (@Sub.legal_top G κ' D q27) (Plot.app (Petit.legal hw q27) q30) :);
                                                                                          (@plot_fun q26 (fun i => NSA.Obj.El I) (fun i x => Obj.Sub (w x)) (internalSpace Dyn) D.zoneSpace (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                                             Sub.instLawZoneSpace) (fun i i_1 => ⊤) q32 :)
                                                                                        exact @Sub.rich_petit _ _ _ qi1 _ _ _ hw (Petit.of_knotted q25 q34)))
  have lo : TwoWay (fun i => f i ⊥ ⊥) := hf _ (fun i => i) (by (set_option backward.isDefEq.respectTransparency false in
                                                                exact @IsInternal.id I)) _ _ (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                  rename_i qi1 _
                                                                                                  have q12 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : Obj.Sub (v q1) ≍ Obj.Sub (v q2)) (q4 : HEq (α := Bot (Obj.Sub
                                                                                                    (v q1))) Sub.instBot (β := Bot (Obj.Sub (v q2))) Sub.instBot) => have q10 := (fun (q5 : Bot (Obj.Sub (v q1))) (q6 : Bot (Obj.Sub (v q1)))
                                                                                                    (q7 : q5 ≍ q6) => have q8 := (@HEq.refl (Obj.Sub (v q1)) (@Bot.bot (Obj.Sub (v q1)) q5) :); (@Eq.ndrec (Bot (Obj.Sub (v q1))) q5 (fun
                                                                                                    (self' : Bot (Obj.Sub (v q1))) => @HEq (Obj.Sub (v q1)) (@Bot.bot (Obj.Sub (v q1)) q5) (Obj.Sub (v q1)) ⊥) q8 q6 (eq_of_heq q7) :) :);
                                                                                                    (@Eq.ndrec (Type 1) (Obj.Sub (v q1)) (fun (α' : Type 1) => ∀ (self : Bot (Obj.Sub (v q1))) (self' : Bot α'), self ≍ self' → HEq
                                                                                                       (α := Obj.Sub (v q1)) ⊥ (β := α') ⊥) q10 (Obj.Sub (v q2)) (eq_of_heq q3) Sub.instBot Sub.instBot q4 :)
                                                                                                  have q17 := fun (q13 : NSA.Obj.El I) (q14 : NSA.Obj.El I) (q15 : v q13 ≍ v q14) => @Eq.ndrec (HX.Obj C) (v q13) (fun X' => Obj.Sub
                                                                                                    (v q13) ≍ Obj.Sub X') (@HEq.refl (Type 1) (Obj.Sub (v q13))) (v q14) (eq_of_heq q15)
                                                                                                  have q18 := RichMeta.Knot.plug (OnKernel.all q17) (@Petit.knotted I _ _ _ v hv)
                                                                                                  have q23 := fun (q19 : NSA.Obj.El I) (q20 : NSA.Obj.El I) (q21 : v q19 ≍ v q20) => @Eq.ndrec (HX.Obj C) (v q19) (fun (X' : HX.Obj C) => HEq
                                                                                                    (α := Bot (Obj.Sub (v q19))) Sub.instBot (β := Bot (Obj.Sub X')) Sub.instBot) (@HEq.refl (Bot (Obj.Sub (v q19))) Sub.instBot) (v q20)
                                                                                                    (eq_of_heq q21)
                                                                                                  have q24 := RichMeta.Knot.plug (OnKernel.all q23) (@Petit.knotted I _ _ _ v hv)
                                                                                                  have q25 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q12) q18) q24
                                                                                                  have q34 := fun (q26 : Probe) => have q32 := (fun (q27 : Probe) (q28 : NSA.Obj.El (Arr q27.obj q26.obj))
                                                                                                    (q29 : NSA.Obj.El q27.obj → NSA.Obj.El I) (q30 : Plot q29) => Plot.app (@Sub.legal_bot G κ C q27) (Plot.app (Petit.legal hv q27) q30) :);
                                                                                                    (@plot_fun q26 (fun i => NSA.Obj.El I) (fun i x => Obj.Sub (v x)) (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn I)
                                                                                                       (fun i x => Sub.instLawZoneSpace) (fun i i_1 => ⊥) q32 :)
                                                                                                  exact @Sub.rich_petit _ _ _ qi1 _ _ _ hv (Petit.of_knotted q25 q34))) (by 
                                                                                       (set_option backward.isDefEq.respectTransparency false in
                                                                                        rename_i qi1
                                                                                        have q12 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : Obj.Sub (w q1) ≍ Obj.Sub (w q2)) (q4 : HEq (α := Bot (Obj.Sub (w q1))) Sub.instBot
                                                                                          (β := Bot (Obj.Sub (w q2))) Sub.instBot) => have q10 := (fun (q5 : Bot (Obj.Sub (w q1))) (q6 : Bot (Obj.Sub (w q1))) (q7 : q5 ≍ q6) =>
                                                                                          have q8 := (@HEq.refl (Obj.Sub (w q1)) (@Bot.bot (Obj.Sub (w q1)) q5) :); (@Eq.ndrec (Bot (Obj.Sub (w q1))) q5 (fun (self' : Bot (Obj.Sub (w q1))) =>
                                                                                          @HEq (Obj.Sub (w q1)) (@Bot.bot (Obj.Sub (w q1)) q5) (Obj.Sub (w q1)) ⊥) q8 q6 (eq_of_heq q7) :) :);
                                                                                          (@Eq.ndrec (Type 1) (Obj.Sub (w q1)) (fun (α' : Type 1) => ∀ (self : Bot (Obj.Sub (w q1))) (self' : Bot α'), self ≍ self' → HEq (α := Obj.Sub
                                                                                             (w q1)) ⊥ (β := α') ⊥) q10 (Obj.Sub (w q2)) (eq_of_heq q3) Sub.instBot Sub.instBot q4 :)
                                                                                        have q17 := fun (q13 : NSA.Obj.El I) (q14 : NSA.Obj.El I) (q15 : w q13 ≍ w q14) => @Eq.ndrec (HX.Obj D) (w q13) (fun X' => Obj.Sub (w q13) ≍ Obj.Sub X')
                                                                                          (@HEq.refl (Type 1) (Obj.Sub (w q13))) (w q14) (eq_of_heq q15)
                                                                                        have q18 := RichMeta.Knot.plug (OnKernel.all q17) (@Petit.knotted I _ _ _ w hw)
                                                                                        have q23 := fun (q19 : NSA.Obj.El I) (q20 : NSA.Obj.El I) (q21 : w q19 ≍ w q20) => @Eq.ndrec (HX.Obj D) (w q19) (fun (X' : HX.Obj D) => HEq (α := Bot
                                                                                          (Obj.Sub (w q19))) Sub.instBot (β := Bot (Obj.Sub X')) Sub.instBot) (@HEq.refl (Bot (Obj.Sub (w q19))) Sub.instBot) (w q20) (eq_of_heq q21)
                                                                                        have q24 := RichMeta.Knot.plug (OnKernel.all q23) (@Petit.knotted I _ _ _ w hw)
                                                                                        have q25 := RichMeta.Knot.plug (RichMeta.Knot.plug (OnKernel.all q12) q18) q24
                                                                                        have q34 := fun (q26 : Probe) => have q32 := (fun (q27 : Probe) (q28 : NSA.Obj.El (Arr q27.obj q26.obj)) (q29 : NSA.Obj.El q27.obj → NSA.Obj.El I)
                                                                                          (q30 : Plot q29) => Plot.app (@Sub.legal_bot G κ' D q27) (Plot.app (Petit.legal hw q27) q30) :);
                                                                                          (@plot_fun q26 (fun i => NSA.Obj.El I) (fun i x => Obj.Sub (w x)) (internalSpace Dyn) D.zoneSpace (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                                             Sub.instLawZoneSpace) (fun i i_1 => ⊥) q32 :)
                                                                                        exact @Sub.rich_petit _ _ _ qi1 _ _ _ hw (Petit.of_knotted q25 q34)))
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1 qi2
                      have q8 := fun (q1 : Obj) (q2 : NSA.Obj.El q1 → NSA.Obj.El I) (q3 : IsInternal q2) (q4 : (i : NSA.Obj.El q1) → Obj.Sub (v (q2 i))) (q5 : (i : NSA.Obj.El q1) → Obj.Sub (w (q2 i))) (q6 : Richly q4) (q7 : Richly q5) =>
                        TwoWay.reward (hf _ _ q3 _ _ q6 q7)
                      exact @reward_cross _ _ _ qi1 _ _ _ _ _ qi2 _ _ _ hx hz q8 hi lo)
                   | (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1 qi2
                      have q8 := fun (q1 : Obj) (q2 : NSA.Obj.El q1 → NSA.Obj.El I) (q3 : IsInternal q2) (q4 : (i : NSA.Obj.El q1) → Obj.Sub (v (q2 i))) (q5 : (i : NSA.Obj.El q1) → Obj.Sub (w (q2 i))) (q6 : Richly q4) (q7 : Richly q5) =>
                        TwoWay.penalty (hf _ _ q3 _ _ q6 q7)
                      exact @penalty_cross _ _ _ qi1 _ _ _ _ _ qi2 _ _ _ hx hz q8 hi lo))

variable {g : ∀ i, (v i).Sub → G.R}

theorem reward_lift (hx : Richly x)
    (hg : RewardOn g) (hi : TwoWay (fun i => g i ⊤)) (lo : TwoWay (fun i => g i ⊥)) :
    Reward (fun i => (x i).lift (g i)) := by unfold lift; (set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qi1
                                                           have q8 := fun (q1 : Obj) (q2 : NSA.Obj.El q1 → NSA.Obj.El I) (q3 : IsInternal q2) (q4 : (i : NSA.Obj.El q1) → Obj.Sub (v (q2 i))) (q5 : (i : NSA.Obj.El q1) → Obj.Sub (v (q2 i)))
                                                             (q6 : Richly q4) (q7 : Richly q5) => hg _ _ q3 _ q6
                                                           exact @reward_cross _ _ _ qi1 _ _ _ _ _ qi1 _ _ (fun i x x_1 => g i x) hx hx q8 hi lo)

theorem penalty_lift (hx : Richly x)
    (hg : PenaltyOn g) (hi : TwoWay (fun i => g i ⊤)) (lo : TwoWay (fun i => g i ⊥)) :
    Penalty (fun i => (x i).lift (g i)) := by unfold lift; (set_option backward.isDefEq.respectTransparency false in
                                                            rename_i qi1
                                                            have q8 := fun (q1 : Obj) (q2 : NSA.Obj.El q1 → NSA.Obj.El I) (q3 : IsInternal q2) (q4 : (i : NSA.Obj.El q1) → Obj.Sub (v (q2 i))) (q5 : (i : NSA.Obj.El q1) → Obj.Sub (v (q2 i)))
                                                              (q6 : Richly q4) (q7 : Richly q5) => hg _ _ q3 _ q6
                                                            exact @penalty_cross _ _ _ qi1 _ _ _ _ _ qi1 _ _ (fun i x x_1 => g i x) hx hx q8 hi lo)

theorem twoway_lift (hx : Richly x)
    (hg : ∀ (J : NSA.Obj.{3}) (r : J → I), IsInternal r →
      ∀ u, Richly u → TwoWay (fun j => g (r j) (u j))) :
    TwoWay (fun i => (x i).lift (g i)) := by unfold lift; (set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qi1
                                                           have q8 := fun (q1 : Obj) (q2 : NSA.Obj.El q1 → NSA.Obj.El I) (q3 : IsInternal q2) (q4 : (i : NSA.Obj.El q1) → Obj.Sub (v (q2 i))) (q5 : (i : NSA.Obj.El q1) → Obj.Sub (v (q2 i)))
                                                             (q6 : Richly q4) (q7 : Richly q5) => hg _ _ q3 _ q6
                                                           exact @twoway_cross _ _ _ qi1 _ _ _ _ _ qi1 _ _ (fun i x x_1 => g i x) hx hx q8)

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
